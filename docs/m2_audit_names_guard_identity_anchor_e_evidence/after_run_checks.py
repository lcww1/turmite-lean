"""after_run_checks.py -- Phase 2 step 5: read-only checks after THE ONE production run of scripts/verify_parity.sh
into docs/m2_audit_names_guard_identity_anchor_e_evidence (EV). Writes nothing; prints its results (the caller keeps
them). Started with the repository as working directory (asserted), so that the relative paths of the baseline hash
list resolve against it; every child process inherits that directory (none is given another).
Checks: the exit status (passed in, as the harness reported it for the background command) and the last line of the
run's output; the number of "Compiled " lines and of lines containing "warning" or "error"; EV holds exactly the
thirteen standard outputs and nothing else; each of them byte for byte (cmp, and both sha256) against its namesake in
OLD (docs/m2_verifier_repair_terminal_contact_evidence, the evidence of 6a1e91bf); the 36 signature blocks and the 96
records of the terminal-sliding pair counted from the files (none beginning _private.); the run's output against
OLD/verify_parity_output.txt; the status of rule 4; nothing staged; `shasum -a 256 -c` of the baseline hash list.
Usage: python3 -I after_run_checks.py REPO RUN_OUTPUT EXIT_STATUS TRACKED_SHA256 PLACED_SCRIPT
"""
import hashlib, os, re, subprocess, sys

REPO, RUN, EXIT, TRACKED, PLACED = sys.argv[1:6]
REPO = os.path.realpath(REPO)
assert os.path.realpath(os.getcwd()) == REPO, 'start me with the repository as working directory'
EV = os.path.join(REPO, 'docs', 'm2_audit_names_guard_identity_anchor_e_evidence')
OLD = os.path.join(REPO, 'docs', 'm2_verifier_repair_terminal_contact_evidence')
OUTPUTS = ['toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt', 'highways_kernel_axiom_audit.txt',
           'highways_theorem_statements.txt', 'plateau_kernel_axiom_audit.txt', 'plateau_theorem_statements.txt',
           'plateau_separation_kernel_axiom_audit.txt', 'plateau_separation_theorem_statements.txt',
           'plateau_first_contact_kernel_axiom_audit.txt', 'plateau_first_contact_theorem_statements.txt',
           'plateau_terminal_sliding_kernel_axiom_audit.txt', 'plateau_terminal_sliding_theorem_statements.txt']
ok_all = []


def check(label, ok, detail=''):
    ok_all.append(ok)
    print(f'[{"ok" if ok else "FAIL"}] {label}' + (f' -- {detail}' if detail else ''))


def sha(p):
    with open(p, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


out = open(RUN, encoding='utf-8', errors='replace').read()
lines = out.splitlines()
last = lines[-1] if lines else ''
check('exit status of the run (as the harness reported it) is 0', EXIT == '0', f'exit status {EXIT}')
check('the last line of the run\'s output is "verify_parity: PASS"', last == 'verify_parity: PASS', repr(last))
compiled = [l for l in lines if l.startswith('Compiled ')]
warn = [l for l in lines if 'warning' in l]
err = [l for l in lines if 'error' in l]
warn_i = [l for l in lines if 'warning' in l.lower()]
err_i = [l for l in lines if 'error' in l.lower()]
print(f'run output: {len(lines)} lines, {len(out.encode())} bytes, sha256 {sha(RUN)}')
check('lines beginning "Compiled "', len(compiled) > 0, f'{len(compiled)}')
check('lines containing "warning" / "error" (as written; and ignoring case)', not warn and not err,
      f'{len(warn)} / {len(err)}; ignoring case {len(warn_i)} / {len(err_i)}')
for l in (warn_i + err_i)[:10]:
    print(f'    {l[:200]}')

entries = sorted(os.listdir(EV))
check('EV holds exactly the thirteen standard outputs and nothing else', entries == sorted(OUTPUTS)
      and all(os.path.isfile(os.path.join(EV, f)) and not os.path.islink(os.path.join(EV, f)) for f in OUTPUTS),
      f'{len(entries)} entries')
for f in OUTPUTS:
    a, b = os.path.join(EV, f), os.path.join(OLD, f)
    r = subprocess.run(['cmp', a, b], capture_output=True, text=True)
    sa, sb = sha(a), sha(b)
    check(f'{f}: cmp identical with OLD; sha256 equal', r.returncode == 0 and sa == sb,
          f'{os.path.getsize(a)} bytes; sha256 {sa}{"" if sa == sb else " vs " + sb}')

st = open(os.path.join(EV, OUTPUTS[12]), encoding='utf-8').read().splitlines()
starts = [l for l in st if l and not l[0].isspace()]
prev = [l for l in st if re.match(r'^@?(TurmiteLean\.[\w.\']+)\s*:', l)]
au = open(os.path.join(EV, OUTPUTS[11]), encoding='utf-8').read().splitlines()
check('terminal-sliding signature blocks counted from the file: 36 (blocks start at a line without leading white space; '
      'the previous milestone\'s parser counts the same)', len(starts) == 36 and len(prev) == 36, f'{len(starts)} / {len(prev)}')
check('terminal-sliding kernel records counted from the file: 96, none beginning _private.', len(au) == 96
      and not any(l.startswith("'_private.") for l in au), f'{len(au)} records')

old_out = os.path.join(OLD, 'verify_parity_output.txt')
r = subprocess.run(['cmp', RUN, old_out], capture_output=True, text=True)
ol = open(old_out, encoding='utf-8', errors='replace').read().splitlines()
only_new = [l for l in lines if l not in set(ol)]
only_old = [l for l in ol if l not in set(lines)]
check('the run\'s output against OLD/verify_parity_output.txt (cmp)', r.returncode == 0,
      f'cmp exit {r.returncode}; {len(lines)} vs {len(ol)} lines; lines only in the new output {len(only_new)}, '
      f'only in the old {len(only_old)}')
for l in only_new[:10]:
    print(f'    only new: {l[:200]}')
for l in only_old[:10]:
    print(f'    only old: {l[:200]}')

status = subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'status', '--porcelain'], capture_output=True,
                        text=True, check=True).stdout.splitlines()
staged = subprocess.run(['git', '-C', REPO, 'diff', '--cached', '--name-only'], capture_output=True, text=True,
                        check=True).stdout.splitlines()
print(f'status of rule 4: {len(status)} lines')
for l in status:
    if not l.startswith('?? docs/postrelease_') and l not in ('?? backups/', '?? docs/m2_audit_names_guard_identity_anchor_e_instruction_verbatim.md'):
        print(f'    {l}')
check('the status holds " M scripts/verify_parity.sh" and "?? docs/m2_audit_names_guard_identity_anchor_e_evidence/" '
      'beyond the 18 lines of the launch', ' M scripts/verify_parity.sh' in status
      and '?? docs/m2_audit_names_guard_identity_anchor_e_evidence/' in status and len(status) == 20, f'{len(status)} lines')
check('nothing staged', not staged, f'{len(staged)}')
check('the placed verifier is the final script (sha256)', sha(os.path.join(REPO, 'scripts', 'verify_parity.sh')) == sha(PLACED),
      sha(os.path.join(REPO, 'scripts', 'verify_parity.sh')))
r = subprocess.run(['shasum', '-a', '256', '-c', TRACKED], capture_output=True, text=True)
okl = [l for l in r.stdout.splitlines() if l.endswith(': OK')]
bad = [l for l in (r.stdout + r.stderr).splitlines() if l and not l.endswith(': OK')]
print(f'shasum -a 256 -c {TRACKED}: exit {r.returncode}; OK {len(okl)}; other lines {len(bad)}')
for l in bad:
    print(f'    {l}')
check('every line of the baseline hash list OK but the verifier\'s', len(okl) == 7113
      and [l for l in bad if 'FAILED' in l and 'open or read' not in l] == ['scripts/verify_parity.sh: FAILED'],
      f'{len(okl)} OK')
print(f'RESULT: {"ALL CHECKS OK" if all(ok_all) else "SOME CHECKS FAILED"} ({sum(ok_all)} of {len(ok_all)})')
sys.exit(0 if all(ok_all) else 1)
