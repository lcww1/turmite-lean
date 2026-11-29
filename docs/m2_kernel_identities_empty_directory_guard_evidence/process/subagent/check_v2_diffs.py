"""check_v2_diffs.py -- Phase 2 step 1, the corrected diff count (kie). make_repaired_v2.py counted removed lines by
excluding every line that begins with '---' (meant for the file header); a removed Lean comment line ('-- ...')
appears in a unified diff as '--- ...' and was therefore not counted, so its v1 -> v2 comment-only check of the
inventory saw no removed line. This script parses the four diffs as unified diffs (header lines only before the first
hunk; inside a hunk: '-' removed, '+' added, ' ' context), recounts hunks, added and removed lines, checks the hunk
line counts against the @@ headers, and checks that every added and removed line of the two v1 -> v2 diffs is a comment
line (verifier '#', inventory '--'). It also re-derives each diff with difflib from the files themselves and compares
the line sets. Reads only; writes A/check_v2_diffs_output.txt (mode 'x'). ASCII."""
import difflib, os, re, sys

A = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
OPEN = os.path.join(os.path.dirname(A), 'kie_inputs_open')
OUT = open(os.path.join(A, 'check_v2_diffs_output.txt'), 'x', encoding='utf-8')
FAIL = []


def say(s):
    OUT.write(s + '\n')
    print(s)


def parse(path):
    hunks, added, removed = [], [], []
    in_hunk = False
    for line in open(path, encoding='utf-8').read().split('\n')[:-1]:
        m = re.match(r'^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@', line)
        if m:
            hunks.append([int(m.group(2) or 1), int(m.group(4) or 1), 0, 0])
            in_hunk = True
            continue
        if not in_hunk:
            continue
        tag, body = line[:1], line[1:]
        if tag == '-':
            removed.append(body)
            hunks[-1][2] += 1
        elif tag == '+':
            added.append(body)
            hunks[-1][3] += 1
        elif tag == ' ':
            hunks[-1][2] += 1
            hunks[-1][3] += 1
        else:
            raise ValueError((path, line[:60]))
    consistent = all(h[0] == h[2] and h[1] == h[3] for h in hunks)
    return len(hunks), added, removed, consistent


pairs = [('verifier_diff_v1_to_v2.txt', os.path.join(A, 'verify_parity_repaired_v1.sh'), os.path.join(A, 'verify_parity_repaired_v2.sh'), '#'),
         ('kernelaudit_diff_v1_to_v2.txt', os.path.join(A, 'KernelAudit_repaired_v1.lean'), os.path.join(A, 'KernelAudit_repaired_v2.lean'), '--'),
         ('verifier_diff_v2.txt', os.path.join(OPEN, 'verify_parity_06fc1f00.sh'), os.path.join(A, 'verify_parity_repaired_v2.sh'), None),
         ('kernelaudit_diff_v2.txt', os.path.join(OPEN, 'KernelAudit_06fc1f00.lean'), os.path.join(A, 'KernelAudit_repaired_v2.lean'), None),
         ('verifier_diff_v1.txt', os.path.join(OPEN, 'verify_parity_06fc1f00.sh'), os.path.join(A, 'verify_parity_repaired_v1.sh'), None),
         ('kernelaudit_diff_v1.txt', os.path.join(OPEN, 'KernelAudit_06fc1f00.lean'), os.path.join(A, 'KernelAudit_repaired_v1.lean'), None)]
for name, a, b, comment in pairs:
    n, added, removed, consistent = parse(os.path.join(A, name))
    al, bl = open(a, encoding='utf-8').read().split('\n'), open(b, encoding='utf-8').read().split('\n')
    d = list(difflib.unified_diff(al, bl, lineterm='', n=3))
    d_added = [l[1:] for l in d[2:] if l.startswith('+')]
    d_removed = [l[1:] for l in d[2:] if l.startswith('-')]
    same = sorted(added) == sorted(d_added) and sorted(removed) == sorted(d_removed)
    ok = consistent and same
    msg = (f'{name}: {n} hunks, {len(added)} added, {len(removed)} removed; hunk headers consistent: {consistent}; '
           f'the same added/removed lines as difflib over the two files: {same}')
    if comment is not None:
        only = all(l.startswith(comment) for l in added + removed)
        ok = ok and only
        msg += f"; every added and removed line begins with '{comment}': {only}"
    say(('ok   ' if ok else 'FAIL ') + msg)
    if not ok:
        FAIL.append(name)
    if comment is not None:
        for l in removed:
            say(f'      - {l}')
        for l in added:
            say(f'      + {l}')
say('RESULT: ' + ('ALL CHECKS MET' if not FAIL else 'FAILED: ' + ', '.join(FAIL)))
OUT.close()
sys.exit(1 if FAIL else 0)
