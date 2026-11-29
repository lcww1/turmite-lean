"""kie_audit.py -- Phase 1 controls of SPECIFICATION K (the kernel identities of the terminal-sliding audit of
scripts/verify_parity.sh), M2 branch lean/m2-kernel-identities-empty-directory-guard-2026-11-28. SCRATCH ONLY: nothing
is written into the repository. Adapted from
docs/m2_audit_names_guard_identity_anchor_e_evidence/regression/audit_controls_nfa.py (its isolated copy and process
discipline are reused; the fixtures and the controls are new).

Usage: python3 -I kie_audit.py SUBCOMMAND [ARGS]
  build      build the isolated copy A/iso ONCE: the tracked files under TurmiteLean/ and scripts/ (the six closed
             Parity modules among them, copied unseen: bytes and hashes only), TurmiteLean.lean, lakefile.toml,
             lake-manifest.json, lean-toolchain and the four docs/*.txt files read by
             scripts/verify_preserved_milestones.py; .lake/build a copy-on-write clone (cp -cR) of REPO/.lake/build;
             no .git, no evidence archive, no link into REPO. Then the version check, `lean --print-prefix`, and the
             parent's own stage build line on the pristine copy.
  (further subcommands are added below as the phase proceeds; each is listed in its own docstring)

Writes ONLY beneath A = the directory of this file:
  A/iso/            the isolated copy. It is a FIXTURE, not a result: every file a state switches is restored from
                    A/iso_pristine/ before every state (deliberately exempt from the no-overwrite rule, rule 11 of
                    the brief); evidence directories that runs write inside it (A/iso/docs/...) are results and are
                    never removed or overwritten.
  A/iso_pristine/   the copy's original bytes of every file that a state may switch.
  A/runs/           standard output and error of every child process (NNN_label.out / .err, opened with 'x').
  A/logs/           one log per invocation and a byte copy of this script as run (opened with 'x').
Child processes: git (read only, always `git -C REPO ...`; it inherits the caller's working directory), cp, diff, sh,
lean/lake (only with A/iso as working directory, one at a time, always under nice -n 19). Every child process except
git runs with A/iso as its working directory. No #eval, no #reduce, no evaluation of any stage.
This file is ASCII; every non-ASCII character it writes is built from code points (chr).
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time

A = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
SP = os.path.dirname(A)
REPO = '/Users/liamwelsh/Claude/turmite-lean'
OPEN = os.path.join(SP, 'kie_inputs_open')
BASE = os.path.join(SP, 'baseline_kie')
OLD = os.path.join(REPO, 'docs', 'm2_audit_names_guard_identity_anchor_e_evidence')
ISO = os.path.join(A, 'iso')
PRISTINE = os.path.join(A, 'iso_pristine')
RUNS = os.path.join(A, 'runs')
LOGS = os.path.join(A, 'logs')
PARENT_SH = os.path.join(OPEN, 'verify_parity_06fc1f00.sh')
PARENT_KA = os.path.join(OPEN, 'KernelAudit_06fc1f00.lean')
assert A.startswith(SP + os.sep) and not A.startswith(REPO + os.sep)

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
    """One child process with the isolated copy as working directory; its output kept under A/runs."""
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
    named = [os.path.join(dp, n) for dp, dn, fn in os.walk(A) for n in dn + fn if 'report' in n.lower()]
    expect('end', 'no name containing "report" beneath A', not named, f'{len(named)}')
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
    expect('build', 'the parent files in OPEN have the sha256 values of the brief',
           sha256b(parent_sh) == '0a28529bc245daf0a569e467032cc6c7a9851b7dd5e1b3143ff36dc1cd5755f9'
           and sha256b(parent_ka) == '14cc59b5b3440de108c27bd750a3257e25bceed518f4763ce994a864cb93115b')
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
    with open(os.path.join(A, 'iso_sources.sha256'), 'x') as f:
        f.writelines(f'{hashes[rel]}  {rel}\n' for rel in files)
    expect('build', f'{len(files)} files copied ({n_tl} under TurmiteLean/, {n_sc} under scripts/, {len(EXTRA)} named); '
           'every copy byte-identical to the repository working tree', len(same) == len(files),
           f'{len(same)} identical; list in A/iso_sources.sha256')
    base = {}
    for line in open(os.path.join(BASE, 'tracked.sha256'), encoding='utf-8'):
        m = re.match(r'^([0-9a-f]{64})  (.+)$', line.rstrip('\n'))
        if m:
            base[m.group(2)] = m.group(1)
    expect('build', f'every copied file equals its entry in baseline_kie/tracked.sha256 ({len(base)} entries)',
           all(base.get(rel) == hashes[rel] for rel in files),
           f'{sum(1 for rel in files if base.get(rel) == hashes[rel])} of {len(files)} equal')
    expect('build', 'the copy\'s verify_parity.sh and KernelAudit.lean are the parent\'s (OPEN) files',
           hashes[VERIFIER] == sha256b(parent_sh) and hashes[STAGE_KA] == sha256b(parent_ka))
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


SUBCOMMANDS = {'build': cmd_build}

if __name__ == '__main__':
    assert len(sys.argv) >= 2 and sys.argv[1] in SUBCOMMANDS, f'usage: kie_audit.py {"|".join(SUBCOMMANDS)} [ARGS]'
    SUBCOMMANDS[sys.argv[1]](sys.argv[2:])
