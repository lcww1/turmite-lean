"""after_run_checks.py -- the read-only checks after THE ONE production run of the final verifier (M2 branch
lean/m2-independent-inventory-case-mode-fallback-2026-11-29, Phase 3 step 3). Adapted from a copy of
docs/m2_kernel_identities_empty_directory_guard_evidence/after_run_checks.py (read only): the previous milestone's
checks, with this milestone's paths, its fourteen outputs, the driver's own line, a line-aligned comparison of the run's
output with the previous one, and the fixture count quoted from the Phase 2 log. It reads; it writes only its output
file.

Usage: python3 -I after_run_checks.py OUTPUT_TXT
  (opened with mode 'x'; everything below is read from the paths named in the constants, all absolute)

Checks, in order:
  1. the run: its exit line and the last line of its output; the number of `Compiled ...` lines and of lines that hold
     `warning` or `error`; the driver's own line (quoted, and how often it occurs); the output against the previous
     milestone's verify_parity_output.txt, aligned line by line (difflib), every differing line listed. Expected: on
     this run's side exactly the driver's line and the scan's count (6 files before, 7 now), on OLD's side exactly the
     old scan line, however difflib groups them. (The first version of this script required two separate stretches;
     difflib reports the two adjacent differences as one, so its check failed on the expected lines: failure F3-1.)
  2. the evidence folder EV holds exactly fourteen regular files: the thirteen historical outputs (the toolchain record
     and the six signature/audit pairs) and plateau_terminal_sliding_kernel_identities.txt.
  3. each of the fourteen against its namesake as COMMITTED at ccf81af0 (the blob's bytes through
     `git -C REPO show ccf81af0...:<path>`, read only) and against the working-tree file in OLD: `cmp` and both sha256.
  4. the statements file: its signature blocks counted (a block starts at a line that does not begin with white space);
     the 96 from the driver's line and, separately, from the stream by THIS script's own decoder (N, the distinct
     identities, the 28 required targets as four-component identities, every dependency identity with its count, the
     trailer, the transcript against the records' texts); the stream against the stage-level stream of the same sources
     (prodstage of Phase 2, workdir A/w3); the fixture count quoted from the Phase 2 stageall log.
  5. the repository: the status, nothing staged, the placed files' sha256, the tracked files against the hash list
     taken before the milestone (every entry recomputed from the working tree; expected to differ: scripts/
     verify_parity.sh alone), and which tracked files have a modification time at or after the run's start (read from
     the run's own start file).
Lines quoted from the run's output (it holds the compiler output of every Parity module, the six closed ones included)
go to the output file only, marked "quoted:", never to the console. Child processes: git (read only: -C REPO show,
ls-files, status, diff --cached), cmp. This file is ASCII.
"""
import calendar, difflib, glob, hashlib, os, re, subprocess, sys, time

REPO = '/Users/liamwelsh/Claude/turmite-lean'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad'
A = SP + '/iif'
EV = REPO + '/docs/m2_independent_inventory_case_mode_fallback_evidence'
OLD_REL = 'docs/m2_kernel_identities_empty_directory_guard_evidence'
OLD = REPO + '/' + OLD_REL
COMMIT = 'ccf81af043c113bb6f9881f75bd38122aead6e2c'
RUN_OUT, RUN_EXIT, RUN_START = A + '/production_run_output.txt', A + '/production_run_exit.txt', A + '/production_run_start.txt'
TRACKED = SP + '/baseline_iif/tracked.sha256'
FINAL_SH, FINAL_DRV = A + '/verify_parity_repaired_v2.sh', A + '/KernelReference_v2.lean'
FINAL_SH_SHA = '7fcce75fa452b27ca40a75256920201281fd8f68442de3727b5f91418fc5b876'
FINAL_DRV_SHA = 'afeaa8f7084206b13f3f58f010df6e6f2ec2f9dda3e6ee875f96d55157dc6e8b'
KA_SHA = '01647aadc01425b3b6ccad6e2c4548a268613737a2dd210e29f20b54073be5a7'
PLACED_TRACKED = ['scripts/verify_parity.sh']
OUTPUTS = ['toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt', 'highways_kernel_axiom_audit.txt',
           'highways_theorem_statements.txt', 'plateau_kernel_axiom_audit.txt', 'plateau_theorem_statements.txt',
           'plateau_separation_kernel_axiom_audit.txt', 'plateau_separation_theorem_statements.txt',
           'plateau_first_contact_kernel_axiom_audit.txt', 'plateau_first_contact_theorem_statements.txt',
           'plateau_terminal_sliding_kernel_axiom_audit.txt', 'plateau_terminal_sliding_theorem_statements.txt']
STREAM = 'plateau_terminal_sliding_kernel_identities.txt'
FOURTEEN = OUTPUTS + [STREAM]
TARGETS = ['shifted_data_iff_record', 'shifted_record_iff', 'shifted_data_iff', 'mask_avoids_K2_iff',
           'shifted_data_iff_K2', 'mask_companion_in_piDom', 'original_mask_avoids_K2', 'contact_cell_on_companion',
           'pi_witness', 'avoidance_fails_at_tau_minus_two', 'exchange_decisions_opposite', 'F1_witness', 'F0_witness',
           'shifted_data_ne_at_tau_minus_two', 'shifted_data_ne_at_tau_minus_one', 'shifted_data_ne_at_tau',
           'shifted_data_ne_at_tau_plus_one', 'four_differences', 'three_record_differences', 'two_step_slide_iff',
           'slide_requires_five', 'returnMask_shift', 'firstSinglePass_shift', 'firstSinglePass_shift_two',
           'slide_package', 'terminal_alternatives', 'terminal_chain_of_first', 'terminal_sliding']
DRIVER_LINE_96 = ('Independent kernel inventory: 96 plateau terminal-sliding declarations; the delivered identity stream '
                  'and transcript are the ones this environment requires.')
SCAN_OLD = 'Proof-source scan passed for 6 plateau terminal-sliding Lean files.'
SCAN_NEW = 'Proof-source scan passed for 7 plateau terminal-sliding Lean files.'
OUT = open(sys.argv[1], 'x', encoding='utf-8')
RESULTS = []
NL = chr(10)


def say(s='', console=True):
    OUT.write(s + NL)
    if console:
        print(s)


def quote(s):
    """A line of the run's output: to the output file only."""
    OUT.write('    quoted: ' + s + NL)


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
lines = out.decode('utf-8', 'replace').split(NL)
if lines and lines[-1] == '':
    lines = lines[:-1]
say(f'  start file: {start_line!r}; exit file: {exit_line!r}')
check(exit_line.startswith('exit status 0 |'), 'the exit status is 0')
check(lines[-1] == 'verify_parity: PASS', f'the last line of the output is "verify_parity: PASS" (it is {lines[-1]!r})')
compiled = [l for l in lines if l.startswith('Compiled ')]
flagged = [l for l in lines if 'warning' in l or 'error' in l]
say(f'  output: {len(out)} bytes, {len(lines)} lines; "Compiled ..." lines: {len(compiled)}; lines holding "warning" or '
    f'"error": {len(flagged)} (quoted in this output file only)')
for l in flagged:
    quote(l[:300])
drv = [i + 1 for i, l in enumerate(lines) if l.startswith('Independent kernel inventory: ')]
check(len(drv) == 1 and lines[drv[0] - 1] == DRIVER_LINE_96,
      f'the driver\'s own line occurs exactly once (line {drv}) and reads: {DRIVER_LINE_96!r}')
old_out = open(OLD + '/verify_parity_output.txt', 'rb').read()
ol = old_out.decode('utf-8', 'replace').split(NL)
if ol and ol[-1] == '':
    ol = ol[:-1]
ops = [op for op in difflib.SequenceMatcher(a=ol, b=lines, autojunk=False).get_opcodes() if op[0] != 'equal']
say(f'  against OLD/verify_parity_output.txt ({len(old_out)} bytes, {len(ol)} lines): {len(ops)} differing stretch(es), '
    'aligned line by line (OLD -> this run):')
# Second version (F3-1): the expected differences are judged by the lines that differ on each side, whatever the
# grouping into stretches (difflib reports the two adjacent differences as ONE stretch).
old_side = [l for tag, i1, i2, j1, j2 in ops for l in ol[i1:i2]]
new_side = [l for tag, i1, i2, j1, j2 in ops for l in lines[j1:j2]]
expected = old_side == [SCAN_OLD] and new_side == [DRIVER_LINE_96, SCAN_NEW]
for tag, i1, i2, j1, j2 in ops:
    if expected:
        say(f'    {tag}: OLD lines {i1 + 1}-{i2} {ol[i1:i2]!r} -> this run lines {j1 + 1}-{j2} {lines[j1:j2]!r}')
    else:
        say(f'    {tag}: OLD lines {i1 + 1}-{i2} ({i2 - i1} lines) -> this run lines {j1 + 1}-{j2} ({j2 - j1} lines) '
            '(the lines are quoted in this output file only)')
        for l in ol[i1:i2]:
            quote('OLD | ' + l[:300])
        for l in lines[j1:j2]:
            quote('NOW | ' + l[:300])
check(expected, 'the output differs from OLD\'s in exactly the two expected lines, whatever their grouping: this run adds '
      'the driver\'s one line and changes the scan\'s count (6 -> 7); no other line differs (OLD side '
      f'{len(old_side)} line(s), this run\'s side {len(new_side)} line(s))')
# ------------------------------------------------------------------------------------------------------- 2. the folder
say('')
say('== 2. the evidence folder')
names = sorted(os.listdir(EV))
kinds = {n: ('file' if os.path.isfile(os.path.join(EV, n)) and not os.path.islink(os.path.join(EV, n)) else 'other')
         for n in names}
check(names == sorted(FOURTEEN) and all(k == 'file' for k in kinds.values()),
      f'EV holds exactly fourteen regular files: the thirteen historical outputs and {STREAM} (it holds {len(names)}: '
      f'{names if names != sorted(FOURTEEN) else "as expected"})')
# ------------------------------------------------------------------------------------------------------- 3. fourteen
say('')
say('== 3. the fourteen outputs against the commit ccf81af0 and against the working tree of OLD')
for f in FOURTEEN:
    ev = open(os.path.join(EV, f), 'rb').read()
    blob = git('show', f'{COMMIT}:{OLD_REL}/{f}', binary=True)
    wt = open(os.path.join(OLD, f), 'rb').read()
    c1 = subprocess.run(['cmp', os.path.join(EV, f), '-'], input=blob, capture_output=True)
    c2 = subprocess.run(['cmp', os.path.join(EV, f), os.path.join(OLD, f)], capture_output=True)
    check(c1.returncode == 0 and c2.returncode == 0 and sha(ev) == sha(blob) == sha(wt),
          f'{f}: cmp against the blob at ccf81af0 exit {c1.returncode}, against OLD exit {c2.returncode}; sha256 EV '
          f'{sha(ev)} blob {sha(blob)} OLD {sha(wt)}; {len(ev)} bytes')
# ------------------------------------------------------------------------------------------------------- 4. counts
say('')
say('== 4. the 36 signature blocks, the 96 identities and the fixture count')
blocks = 0
for line in open(os.path.join(EV, 'plateau_terminal_sliding_theorem_statements.txt'), encoding='utf-8').read().splitlines():
    if line and not line[0].isspace():
        blocks += 1
check(blocks == 36, f'signature blocks in plateau_terminal_sliding_theorem_statements.txt (a block starts at a line that '
      f'does not begin with white space): {blocks}')
check(len(drv) == 1, f'the 96 from the DRIVER\'S OWN LINE (its count comes from the live environment): line {drv} of the '
      f'output, {len(drv)} occurrence(s): {DRIVER_LINE_96!r}')


def decode_name(field):
    parts = field.split('/')
    assert re.fullmatch('0|[1-9][0-9]*', parts[0]) and len(parts) == int(parts[0]) + 1, field
    comps = []
    for p in parts[1:]:
        if p.startswith('s:'):
            assert re.fullmatch('(?:[0-9a-f][0-9a-f])*', p[2:]), p
            comps.append(('s', bytes.fromhex(p[2:]).decode('utf-8')))
        else:
            assert re.fullmatch('n:(?:0|[1-9][0-9]*)', p), p
            comps.append(('n', p[2:]))
    return tuple(comps)


stream = open(os.path.join(EV, STREAM), 'rb').read()
assert all(b == 10 or 32 <= b <= 126 for b in stream) and stream.endswith(NL.encode())
sl = stream[:-1].decode('ascii').split(NL)
m = re.fullmatch('turmite-lean-kernel-identities 1 plateau_terminal_sliding (0|[1-9][0-9]*)', sl[0])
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
check(N == len(records) == 96, f'the stream by this script\'s decoder: N in the header {N}; records {len(records)}')
check(len(set(ids)) == 96, f'distinct declaration identities: {len(set(ids))} (four components: '
      f'{sum(1 for x in ids if len(x) == 4)}, five: {sum(1 for x in ids if len(x) == 5)})')
check(tr == ['end', str(N), str(sum(len(r[1]) for r in records)), str(sum(len(r[2]) for r in records))],
      f'the trailer {sl[-1]!r} holds the true totals')
missing = [t for t in TARGETS if (('s', 'TurmiteLean'), ('s', 'Highways'), ('s', 'PlateauTerminalSliding'), ('s', t)) not in set(ids)]
check(len(TARGETS) == 28 and not missing, f'the 28 required targets are present as four-component identities '
      f'(missing: {missing})')
deps = {}
for r in records:
    for d in r[1]:
        deps[d] = deps.get(d, 0) + 1
for d, c in sorted(deps.items()):
    say(f'  dependency identity {[x[1] for x in d]} (components, all strings: {all(t == "s" for t, _ in d)}): {c} records')
check(set(deps) <= {(('s', 'propext'),), (('s', 'Classical'), ('s', 'choice')), (('s', 'Quot'), ('s', 'sound'))},
      'every dependency identity is propext, Classical.choice or Quot.sound')
transcript = open(os.path.join(EV, 'plateau_terminal_sliding_kernel_axiom_audit.txt'), 'rb').read()
check(transcript == b''.join(r[2] + NL.encode() for r in records), 'the transcript is the records\' texts, each followed '
      'by one LF')
stage_dirs = sorted(glob.glob(A + '/w3/stage/prodstage_*'))
check(len(stage_dirs) == 1, f'one prodstage folder of Phase 2 in A/w3/stage: {stage_dirs}')
stage = open(os.path.join(stage_dirs[0], STREAM), 'rb').read()
check(stream == stage, f'the stream is BYTE-IDENTICAL to the stage-level stream of the same sources '
      f'({stage_dirs[0]}/{STREAM}): sha256 {sha(stream)} vs {sha(stage)}')
logs = sorted(glob.glob(A + '/w3/logs/*_stageall.txt'))
fc = [l.strip() for l in open(logs[0], encoding='utf-8').read().splitlines() if 'FIXTURE COUNT' in l] if len(logs) == 1 else []
check(len(logs) == 1 and len(fc) == 1 and ' 112 declarations' in fc[0],
      f'the fixture count, quoted from the Phase 2 log {logs}: {fc}')
# ------------------------------------------------------------------------------------------------------- 5. repository
say('')
say('== 5. the repository')
status = git('--no-optional-locks', 'status', '--porcelain').splitlines()
say(f'  status --porcelain: {len(status)} lines')
for l in status:
    say(f'    {l}')
staged = git('diff', '--cached', '--name-only').splitlines()
check(not staged, f'nothing staged ({len(staged)})')
vh = sha(open(REPO + '/scripts/verify_parity.sh', 'rb').read())
kh = sha(open(REPO + '/scripts/plateau_terminal_sliding/KernelReference.lean', 'rb').read())
ah = sha(open(REPO + '/scripts/plateau_terminal_sliding/KernelAudit.lean', 'rb').read())
check(vh == FINAL_SH_SHA == sha(open(FINAL_SH, 'rb').read()) and kh == FINAL_DRV_SHA == sha(open(FINAL_DRV, 'rb').read())
      and ah == KA_SHA, f'the placed files are the final files (verify_parity.sh {vh}, KernelReference.lean {kh}) and '
      f'KernelAudit.lean is unchanged ({ah})')
bad, okc, total = [], 0, 0
for line in open(TRACKED, encoding='utf-8'):
    mm = re.match('^([0-9a-f]{64})  (.+)$', line.rstrip(NL))
    if not mm:
        continue
    total += 1
    p = os.path.join(REPO, mm.group(2))
    h = sha(open(p, 'rb').read()) if os.path.isfile(p) else None
    if h == mm.group(1):
        okc += 1
    else:
        bad.append(mm.group(2))
check(sorted(bad) == sorted(PLACED_TRACKED), f'tracked files against {TRACKED}: {okc} of {total} equal; differing: {bad}')
start = calendar.timegm(time.strptime(start_line, '%a %b %d %H:%M:%S %Z %Y'))
tracked = [p for p in git('ls-files', '-z').split(chr(0)) if p]
newer = sorted(p for p in tracked if os.path.lexists(os.path.join(REPO, p)) and os.lstat(os.path.join(REPO, p)).st_mtime >= start)
say(f'  tracked files ({len(tracked)}) whose modification time is at or after the run\'s start ({start_line}): {len(newer)}')
for p in newer:
    st = os.lstat(os.path.join(REPO, p))
    say(f'    {p}  (modified {time.strftime("%H:%M:%S", time.gmtime(st.st_mtime))} UTC; content equal to its baseline '
        f'entry: {p not in bad})')
say('')
say(f'RESULT: {sum(RESULTS)} checks met, {len(RESULTS) - sum(RESULTS)} not met')
OUT.close()
sys.exit(0 if all(RESULTS) else 1)
