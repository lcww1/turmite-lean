"""after_run_checks.py -- the read-only checks after THE ONE production run of the repaired verifier (M2 branch
lean/m2-kernel-identities-empty-directory-guard-2026-11-28, Phase 2 step 5). It reads; it writes only its output file.

Usage: python3 -I after_run_checks.py OUTPUT_TXT
  (opened with mode 'x'; everything below is read from the paths named in the constants, all absolute)

Checks, in order:
  1. the run: its exit line and the last line of its output; the number of `Compiled ...` lines and of lines that hold
     `warning` or `error`; the output against the previous milestone's verify_parity_output.txt (byte-identical, or every
     differing line by position).
  2. the evidence folder EV holds exactly fourteen files: the thirteen historical outputs and
     plateau_terminal_sliding_kernel_identities.txt.
  3. each of the thirteen outputs against its namesake as COMMITTED at 06fc1f00 (the blob's bytes through
     `git -C REPO show 06fc1f00...:<path>`, read only) and against the working-tree file in OLD: `cmp` and both sha256.
  4. the statements file: its signature blocks counted (a block starts at a line that does not begin with white space);
     the stream decoded by THIS script's own decoder (not the verifier's lines): N, the distinct identities, the 28
     required targets as four-component identities, every dependency identity with its count, the trailer, the
     transcript against the records' texts; and the stream compared byte for byte with the stage-level stream of the
     same sources (R-prod-stage of Phase 2).
  5. the repository: the status, nothing staged, the tracked files against the hash list taken before the milestone
     (every entry recomputed from the working tree), and which tracked files have a modification time at or after the
     run's start (read from the run's own start file).
Child processes: git (read only: -C REPO show, ls-files, status, diff --cached), cmp. This file is ASCII.
"""
import calendar, hashlib, os, re, subprocess, sys, time

REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
A = SP + '/kie'
EV = REPO + '/docs/m2_kernel_identities_empty_directory_guard_evidence'
OLD_REL = 'docs/m2_audit_names_guard_identity_anchor_e_evidence'
OLD = REPO + '/' + OLD_REL
COMMIT = '06fc1f001bd232dd2ffccab1822e9a680baa9cd0'
RUN_OUT, RUN_EXIT, RUN_START = A + '/production_run_output.txt', A + '/production_run_exit.txt', A + '/production_run_start.txt'
STAGE_STREAM = A + '/r2/stage/prodstage_20261129T000940Z_prodstage/plateau_terminal_sliding_kernel_identities.txt'
TRACKED = SP + '/baseline_kie/tracked.sha256'
PLACED = ['scripts/verify_parity.sh', 'scripts/plateau_terminal_sliding/KernelAudit.lean']
OUTPUTS = ['toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt', 'highways_kernel_axiom_audit.txt',
           'highways_theorem_statements.txt', 'plateau_kernel_axiom_audit.txt', 'plateau_theorem_statements.txt',
           'plateau_separation_kernel_axiom_audit.txt', 'plateau_separation_theorem_statements.txt',
           'plateau_first_contact_kernel_axiom_audit.txt', 'plateau_first_contact_theorem_statements.txt',
           'plateau_terminal_sliding_kernel_axiom_audit.txt', 'plateau_terminal_sliding_theorem_statements.txt']
STREAM = 'plateau_terminal_sliding_kernel_identities.txt'
TARGETS = ['shifted_data_iff_record', 'shifted_record_iff', 'shifted_data_iff', 'mask_avoids_K2_iff',
           'shifted_data_iff_K2', 'mask_companion_in_piDom', 'original_mask_avoids_K2', 'contact_cell_on_companion',
           'pi_witness', 'avoidance_fails_at_tau_minus_two', 'exchange_decisions_opposite', 'F1_witness', 'F0_witness',
           'shifted_data_ne_at_tau_minus_two', 'shifted_data_ne_at_tau_minus_one', 'shifted_data_ne_at_tau',
           'shifted_data_ne_at_tau_plus_one', 'four_differences', 'three_record_differences', 'two_step_slide_iff',
           'slide_requires_five', 'returnMask_shift', 'firstSinglePass_shift', 'firstSinglePass_shift_two',
           'slide_package', 'terminal_alternatives', 'terminal_chain_of_first', 'terminal_sliding']
OUT = open(sys.argv[1], 'x', encoding='utf-8')
RESULTS = []


def say(s='', console=True):
    """Every line goes to the output file; lines quoted from the run's output (which holds the compiler output of every
    Parity module, the six closed ones included) go to the file only, never to the console."""
    OUT.write(s + '\n')
    if console:
        print(s)


def check(ok, what):
    RESULTS.append(ok)
    say(('ok   ' if ok else 'FAIL ') + what)
    return ok


def sha(b):
    return hashlib.sha256(b).hexdigest()


def git(*a, binary=False):
    r = subprocess.run(['git', '-C', REPO, *a], capture_output=True, check=True)
    return r.stdout if binary else r.stdout.decode('utf-8')


say(f'after_run_checks.py -- {time.strftime("%Y-%m-%d %H:%M:%S UTC", time.gmtime())}')
say(f'  the evidence folder {EV}; the reference {OLD}; the commit {COMMIT}')
# ------------------------------------------------------------------------------------------------------- 1. the run
say('')
say('== 1. the run')
exit_line = open(RUN_EXIT, encoding='utf-8').read().strip()
start_line = open(RUN_START, encoding='utf-8').read().strip()
out = open(RUN_OUT, 'rb').read()
lines = out.decode('utf-8', 'replace').split('\n')
if lines and lines[-1] == '':
    lines = lines[:-1]
say(f'  start file: {start_line!r}; exit file: {exit_line!r}')
check(exit_line.startswith('exit status 0 |'), 'the exit status is 0')
check(lines[-1] == 'verify_parity: PASS', f'the last line of the output is "verify_parity: PASS" (it is {lines[-1]!r})')
compiled = [l for l in lines if l.startswith('Compiled ')]
flagged = [l for l in lines if 'warning' in l or 'error' in l]
say(f'  output: {len(out)} bytes, {len(lines)} lines; "Compiled ..." lines: {len(compiled)}; lines holding "warning" or '
    f'"error": {len(flagged)}')
for l in flagged:
    say(f'    flagged: {l[:200]!r}', console=False)
old_out = open(OLD + '/verify_parity_output.txt', 'rb').read()
if out == old_out:
    say('  the output is BYTE-IDENTICAL to OLD/verify_parity_output.txt')
else:
    ol = old_out.decode('utf-8', 'replace').split('\n')
    if ol and ol[-1] == '':
        ol = ol[:-1]
    say(f'  the output DIFFERS from OLD/verify_parity_output.txt ({len(old_out)} bytes, {len(ol)} lines); every differing '
        'line by position (this run | OLD):')
    n = max(len(lines), len(ol))
    ndiff = 0
    for i in range(n):
        a = lines[i] if i < len(lines) else '<absent>'
        b = ol[i] if i < len(ol) else '<absent>'
        if a != b:
            ndiff += 1
            say(f'    line {i + 1}: {a[:180]!r} | {b[:180]!r}', console=False)
    say(f'  differing lines: {ndiff} (listed in this output file only)')
# ------------------------------------------------------------------------------------------------------- 2. the folder
say('')
say('== 2. the evidence folder')
names = sorted(os.listdir(EV))
kinds = {n: ('file' if os.path.isfile(os.path.join(EV, n)) and not os.path.islink(os.path.join(EV, n)) else 'other') for n in names}
check(names == sorted(OUTPUTS + [STREAM]) and all(k == 'file' for k in kinds.values()),
      f'EV holds exactly fourteen regular files, the thirteen historical outputs and {STREAM} (it holds {len(names)}: '
      f'{names if names != sorted(OUTPUTS + [STREAM]) else "as expected"})')
# ------------------------------------------------------------------------------------------------------- 3. thirteen
say('')
say('== 3. the thirteen outputs against the commit and against the working tree of OLD')
for f in OUTPUTS:
    ev = open(os.path.join(EV, f), 'rb').read()
    blob = git('show', f'{COMMIT}:{OLD_REL}/{f}', binary=True)
    wt = open(os.path.join(OLD, f), 'rb').read()
    c1 = subprocess.run(['cmp', os.path.join(EV, f), '-'], input=blob, capture_output=True)
    c2 = subprocess.run(['cmp', os.path.join(EV, f), os.path.join(OLD, f)], capture_output=True)
    check(c1.returncode == 0 and c2.returncode == 0 and sha(ev) == sha(blob) == sha(wt),
          f'{f}: cmp against the blob at 06fc1f00 exit {c1.returncode}, against OLD exit {c2.returncode}; sha256 EV {sha(ev)} '
          f'blob {sha(blob)} OLD {sha(wt)}; {len(ev)} bytes')
# ------------------------------------------------------------------------------------------------------- 4. counts
say('')
say('== 4. the 36 signature blocks and the 96 identities')
blocks = 0
for line in open(os.path.join(EV, 'plateau_terminal_sliding_theorem_statements.txt'), encoding='utf-8').read().splitlines():
    if line and not line[0].isspace():
        blocks += 1
check(blocks == 36, f'signature blocks in plateau_terminal_sliding_theorem_statements.txt (a block starts at a line that '
      f'does not begin with white space): {blocks}')


def decode_name(field):
    parts = field.split('/')
    assert re.fullmatch(r'0|[1-9][0-9]*', parts[0]) and len(parts) == int(parts[0]) + 1, field
    comps = []
    for p in parts[1:]:
        if p.startswith('s:'):
            assert re.fullmatch(r'(?:[0-9a-f]{2})*', p[2:]), p
            comps.append(('s', bytes.fromhex(p[2:]).decode('utf-8')))
        else:
            assert re.fullmatch(r'n:(?:0|[1-9][0-9]*)', p), p
            comps.append(('n', p[2:]))
    return tuple(comps)


stream = open(os.path.join(EV, STREAM), 'rb').read()
assert all(b == 10 or 32 <= b <= 126 for b in stream) and stream.endswith(b'\n')
sl = stream[:-1].decode('ascii').split('\n')
m = re.fullmatch(r'turmite-lean-kernel-identities 1 plateau_terminal_sliding (0|[1-9][0-9]*)', sl[0])
assert m, sl[0]
N = int(m.group(1))
records = []
for i, line in enumerate(sl[1:-1]):
    f = line.split(' ')
    assert f[0] == 'D' and f[1] == str(i), line[:80]
    d = int(f[3])
    assert len(f) == d + 5
    records.append((decode_name(f[2]), [decode_name(x) for x in f[4:4 + d]], bytes.fromhex(f[-1])))
tr = sl[-1].split(' ')
ids = [r[0] for r in records]
check(N == len(records) == 96, f'N in the header {N}; records {len(records)}')
check(len(set(ids)) == 96, f'distinct declaration identities: {len(set(ids))}')
check(tr == ['end', str(N), str(sum(len(r[1]) for r in records)), str(sum(len(r[2]) for r in records))],
      f'the trailer {sl[-1]!r} holds the true totals')
missing = [t for t in TARGETS if (('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauTerminalSliding'), ('s', t)) not in set(ids)]
check(not missing, f'the 28 required targets are present as four-component identities (missing: {missing})')
deps = {}
for r in records:
    for d in r[1]:
        deps[d] = deps.get(d, 0) + 1
for d, c in sorted(deps.items()):
    say(f'  dependency identity {[x[1] for x in d]} (components, all strings: {all(t == "s" for t, _ in d)}): {c} records')
check(set(deps) <= {(('s', 'propext'),), (('s', 'Classical'), ('s', 'choice')), (('s', 'Quot'), ('s', 'sound'))},
      'every dependency identity is propext, Classical.choice or Quot.sound')
transcript = open(os.path.join(EV, 'plateau_terminal_sliding_kernel_axiom_audit.txt'), 'rb').read()
check(transcript == b''.join(r[2] + b'\n' for r in records), 'the transcript is the records\' texts, each followed by one LF')
stage = open(STAGE_STREAM, 'rb').read()
check(stream == stage, f'the stream is BYTE-IDENTICAL to the stage-level stream of the same sources ({STAGE_STREAM}): '
      f'sha256 {sha(stream)} vs {sha(stage)}')
# ------------------------------------------------------------------------------------------------------- 5. repository
say('')
say('== 5. the repository')
status = git('--no-optional-locks', 'status', '--porcelain').splitlines()
say(f'  status --porcelain: {len(status)} lines')
for l in status:
    say(f'    {l}')
staged = git('diff', '--cached', '--name-only').splitlines()
check(not staged, f'nothing staged ({len(staged)})')
bad, okc, total = [], 0, 0
for line in open(TRACKED, encoding='utf-8'):
    mm = re.match(r'^([0-9a-f]{64})  (.+)$', line.rstrip('\n'))
    if not mm:
        continue
    total += 1
    p = os.path.join(REPO, mm.group(2))
    h = sha(open(p, 'rb').read()) if os.path.isfile(p) else None
    if h == mm.group(1):
        okc += 1
    else:
        bad.append(mm.group(2))
check(sorted(bad) == sorted(PLACED), f'tracked files against {TRACKED}: {okc} of {total} equal; differing: {bad}')
start = calendar.timegm(time.strptime(start_line, '%a %b %d %H:%M:%S %Z %Y'))
tracked = [p for p in git('ls-files', '-z').split('\0') if p]
newer = sorted(p for p in tracked if os.path.lexists(os.path.join(REPO, p)) and os.lstat(os.path.join(REPO, p)).st_mtime >= start)
say(f'  tracked files whose modification time is at or after the run\'s start ({start_line}): {len(newer)}')
for p in newer:
    st = os.lstat(os.path.join(REPO, p))
    say(f'    {p}  (modified {time.strftime("%H:%M:%S", time.gmtime(st.st_mtime))} UTC; content equal to its baseline '
        f'entry: {p not in bad})')
say('')
say(f'RESULT: {sum(RESULTS)} checks met, {len(RESULTS) - sum(RESULTS)} not met')
OUT.close()
sys.exit(0 if all(RESULTS) else 1)
