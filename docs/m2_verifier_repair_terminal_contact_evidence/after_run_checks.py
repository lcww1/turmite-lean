"""after_run_checks.py -- Phase 2, step 6: read-only checks after THE ONE production run of scripts/verify_parity.sh.

Usage: python3 -I after_run_checks.py --repo REPO --output RUN_OUTPUT --exit-status N --tracked-hashes LIST --out OUT_TEXT
       [--placed-sha256 HEX]
--exit-status is the run's exit status as reported by the harness's completion notice (the run command was alone).
Writes OUT_TEXT (mode 'x') and prints it. Reads only; starts only: cmp, git (read only: status --porcelain with
--no-optional-locks, diff --cached --name-only), shasum -a 256 -c, ps. Lines of the run's output that belong to the
compilation of one of the six closed Parity modules are never displayed (only counted, by line number).
"""
import argparse, hashlib, os, re, subprocess, sys

ap = argparse.ArgumentParser()
ap.add_argument('--repo', required=True)
ap.add_argument('--output', required=True)
ap.add_argument('--exit-status', type=int, required=True)
ap.add_argument('--tracked-hashes', required=True)
ap.add_argument('--out', required=True)
ap.add_argument('--placed-sha256')
args = ap.parse_args()
REPO = os.path.realpath(args.repo)
EV = os.path.join(REPO, 'docs', 'm2_verifier_repair_terminal_contact_evidence')
BASE = os.path.join(REPO, 'docs', 'm2_plateau_terminal_sliding_evidence')
OUTPUTS = ['toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt', 'highways_kernel_axiom_audit.txt',
           'highways_theorem_statements.txt', 'plateau_kernel_axiom_audit.txt', 'plateau_theorem_statements.txt',
           'plateau_separation_kernel_axiom_audit.txt', 'plateau_separation_theorem_statements.txt',
           'plateau_first_contact_kernel_axiom_audit.txt', 'plateau_first_contact_theorem_statements.txt',
           'plateau_terminal_sliding_kernel_axiom_audit.txt', 'plateau_terminal_sliding_theorem_statements.txt']
CLOSED = ['BlankReplayCandidates', 'BlankReplayCorrespondence', 'BlankReplayCoverage', 'BlankReplayObservation',
          'BlankReplayState', 'ReplayTraversal']
LINES, RESULTS = [], []


def say(s=''):
    LINES.append(s)
    print(s, flush=True)


def check(label, ok, detail=''):
    RESULTS.append(ok)
    say(f'[{"ok" if ok else "NOT OK"}] {label}' + (f' -- {detail}' if detail else ''))


def sha(p):
    with open(p, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def closed_ranges(lines):
    """Line indices produced while compiling a closed module: after the previous 'Compiled ...' line, up to and
    including the 'Compiled TurmiteLean/Parity/<closed>.lean' line."""
    hidden, start = set(), 0
    for i, l in enumerate(lines):
        if l.startswith('Compiled '):
            if any(l == f'Compiled TurmiteLean/Parity/{m}.lean' for m in CLOSED):
                hidden.update(range(start, i + 1))
            start = i + 1
    return hidden


say(f'after_run_checks.py -- production run output {args.output}')
out_bytes = open(args.output, 'rb').read()
out = out_bytes.decode('utf-8', errors='replace').splitlines()
say(f'exit status (from the completion notice): {args.exit_status}; last line: {out[-1] if out else ""!r}')
check('the run exited 0 and its last line is "verify_parity: PASS"',
      args.exit_status == 0 and out and out[-1] == 'verify_parity: PASS')
base_out_path = os.path.join(BASE, 'verify_parity_output.txt')
base_bytes = open(base_out_path, 'rb').read()
base = base_bytes.decode('utf-8', errors='replace').splitlines()
n_comp, n_comp_base = sum(l.startswith('Compiled ') for l in out), sum(l.startswith('Compiled ') for l in base)
check(f'"Compiled ..." lines: {n_comp} (baseline output: {n_comp_base}; the brief: 258)', n_comp == 258 == n_comp_base)
hidden = closed_ranges(out)
for word in ('warning', 'error'):
    idx = [i for i, l in enumerate(out) if word in l]
    idx_ci = [i for i, l in enumerate(out) if word in l.lower()]
    say(f'lines containing {word!r}: {len(idx)} (case-insensitive: {len(idx_ci)}); in the output of a closed module: '
        f'{sum(i in hidden for i in idx_ci)}')
    for i in idx_ci:
        say(f'    line {i + 1}: ' + ('<output of a closed module, not displayed>' if i in hidden else repr(out[i])))
same_out = out_bytes == base_bytes
say(f'run output: {len(out_bytes)} bytes, {len(out)} lines; baseline verify_parity_output.txt: {len(base_bytes)} bytes, '
    f'{len(base)} lines; byte-identical: {"yes" if same_out else "NO"}')
if not same_out:
    import difflib
    hidden_base = closed_ranges(base)
    sm = difflib.SequenceMatcher(a=base, b=out, autojunk=False)
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag == 'equal':
            continue
        say(f'  {tag}: baseline lines {i1 + 1}-{i2} / run lines {j1 + 1}-{j2}')
        for i in range(i1, i2):
            say(f'    - {i + 1}: ' + ('<closed-module output, not displayed>' if i in hidden_base else repr(base[i])))
        for j in range(j1, j2):
            say(f'    + {j + 1}: ' + ('<closed-module output, not displayed>' if j in hidden else repr(out[j])))
check('the run\'s output equals the baseline verify_parity_output.txt byte for byte', same_out)

say('')
present = sorted(os.listdir(EV)) if os.path.isdir(EV) else []
check(f'EV holds exactly the thirteen outputs ({len(present)} entries)', present == sorted(OUTPUTS),
      f'extra: {sorted(set(present) - set(OUTPUTS))}; missing: {sorted(set(OUTPUTS) - set(present))}')
for f in OUTPUTS:
    a, b = os.path.join(EV, f), os.path.join(BASE, f)
    r = subprocess.run(['cmp', a, b], capture_output=True, text=True)
    check(f'cmp {f}: {"identical" if r.returncode == 0 else "DIFFERENT"}; sha256 new {sha(a)} / baseline {sha(b)}',
          r.returncode == 0 and sha(a) == sha(b))
audit = open(os.path.join(EV, OUTPUTS[11]), encoding='utf-8').read().splitlines()
blocks = [l for l in open(os.path.join(EV, OUTPUTS[12]), encoding='utf-8').read().splitlines()
          if re.match(r'^@?(TurmiteLean\.[\w.\']+)\s*:', l)]
check(f'terminal-sliding pair, counted from the files: {len(blocks)} signature blocks, {len(audit)} records, '
      f'{sum(l.startswith(chr(39) + "_private.") for l in audit)} beginning \'_private.',
      len(blocks) == 36 and len(audit) == 96 and not any(l.startswith("'_private.") for l in audit))

say('')
st = subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'status', '--porcelain'], capture_output=True,
                    text=True, check=True).stdout.splitlines()
say(f'status (rule 4): {len(st)} lines')
for l in st:
    say('    ' + l)
author = [l for l in st if l.startswith('?? ') and (l == '?? backups/' or l.startswith('?? docs/postrelease_'))]
expected_extra = [' M scripts/verify_parity.sh', '?? docs/m2_verifier_repair_terminal_contact_evidence/',
                  '?? docs/m2_verifier_repair_terminal_contact_instruction_verbatim.md']
check('status = the verifier modified, the new evidence directory untracked, the record, and the author\'s 17',
      sorted(set(st) - set(author)) == sorted(expected_extra) and len(author) == 17 and len(st) == 20)
staged = subprocess.run(['git', '-C', REPO, '--no-optional-locks', 'diff', '--cached', '--name-only'],
                        capture_output=True, text=True, check=True).stdout.splitlines()
check(f'nothing staged ({len(staged)} entries)', not staged)
assert os.path.realpath(os.getcwd()) == REPO, 'run me from the repository (the list holds relative paths)'
r = subprocess.run(['shasum', '-a', '256', '-c', args.tracked_hashes], capture_output=True, text=True)
ok_n = sum(1 for l in r.stdout.splitlines() if l.endswith(': OK'))
failed = [l for l in r.stdout.splitlines() if not l.endswith(': OK')]
say(f'shasum -a 256 -c {args.tracked_hashes}: exit {r.returncode}; {ok_n} OK; other lines: {failed}')
check('6953 OK and one FAILED, the verifier', ok_n == 6953 and failed == ['scripts/verify_parity.sh: FAILED'])
if args.placed_sha256:
    check(f'the placed verifier still has sha256 {args.placed_sha256}',
          sha(os.path.join(REPO, 'scripts', 'verify_parity.sh')) == args.placed_sha256)

say('')
ps = subprocess.run(['ps', '-axo', 'pid=,ppid=,comm=,args='], capture_output=True, text=True, check=True).stdout
rows = []
for line in ps.splitlines():
    parts = line.split(None, 3)
    if len(parts) >= 3:
        rows.append((int(parts[0]), int(parts[1]), parts[2], parts[3] if len(parts) > 3 else ''))
parent = {p: pp for p, pp, _, _ in rows}
mine_chain, p = set(), os.getpid()
while p in parent and p not in mine_chain:
    mine_chain.add(p)
    p = parent[p]
scratch = os.path.dirname(os.path.realpath(args.out))
mine = [(p, os.path.basename(c)) for p, pp, c, a in rows if p not in mine_chain and
        (os.path.basename(c) in ('lean', 'lake') or scratch in a or '/scripts/verify_parity.sh' in a)]
say(f'processes of mine still running (lean/lake anywhere, or a command naming my scratch folder or the verifier), '
    f'this checker and its parent shells excluded: {mine if mine else "none"}')
check('no process of mine left running', not mine)
say('')
say(f'checks: {sum(RESULTS)} ok, {len(RESULTS) - sum(RESULTS)} NOT OK')
with open(args.out, 'x') as f:
    f.write('\n'.join(LINES) + '\n')
sys.exit(0 if all(RESULTS) else 1)
