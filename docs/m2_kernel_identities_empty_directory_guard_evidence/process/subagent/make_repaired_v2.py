"""make_repaired_v2.py -- Phase 2 step 1 (kie). Builds the second versions from the first:
  A/verify_parity_repaired_v2.sh   = A/verify_parity_repaired_v1.sh with wording change (a) of the Phase 2 brief
  A/KernelAudit_repaired_v2.lean   = A/KernelAudit_repaired_v1.lean with wording change (b)
Each change is an exact line-range replacement of comment lines, checked to occur exactly once; the unchanged leading
lines of each comment paragraph are kept, the rest of the paragraph is re-wrapped greedily (width 120, no break at a
hyphen), as the neighbouring lines are. Then: the diffs v1 -> v2 (A/verifier_diff_v1_to_v2.txt,
A/kernelaudit_diff_v1_to_v2.txt) and parent -> v2 (A/verifier_diff_v2.txt, A/kernelaudit_diff_v2.txt); the check that
the v1 -> v2 diffs touch comment lines only; `sh -n` of the verifier; both Python here-documents of the verifier
compiled and checked to hold no byte outside ASCII; the forbidden words of the stage's source scan absent from the
inventory script; lines, bytes and sha256. Every output is opened with mode 'x'. This script is ASCII.
"""
import hashlib, os, re, subprocess, sys, textwrap

A = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
OPEN = os.path.join(os.path.dirname(A), 'kie_inputs_open')
V1_SH, V1_KA = os.path.join(A, 'verify_parity_repaired_v1.sh'), os.path.join(A, 'KernelAudit_repaired_v1.lean')
V2_SH, V2_KA = os.path.join(A, 'verify_parity_repaired_v2.sh'), os.path.join(A, 'KernelAudit_repaired_v2.lean')
P_SH, P_KA = os.path.join(OPEN, 'verify_parity_06fc1f00.sh'), os.path.join(OPEN, 'KernelAudit_06fc1f00.lean')
sha = lambda b: hashlib.sha256(b).hexdigest()
FAIL = []


def check(ok, what):
    print(('ok   ' if ok else 'FAIL ') + what)
    if not ok:
        FAIL.append(what)


v1_sh, v1_ka = open(V1_SH, 'rb').read(), open(V1_KA, 'rb').read()
check(sha(v1_sh) == '47615906413bb9a2c1213404adccb67e98b2c89f032fab4dff6240308b8296e8'
      and sha(v1_ka) == '27fed9b93f4e4602aad5b9dcf8155bb87db669031d2805f8ea2cdac94eb9e75f', 'the v1 files have the sha256 of Phase 1')


def rewrap(prefix, kept, rest):
    """kept: the unchanged leading lines (with their prefix); rest: the remaining text of the paragraph, re-wrapped."""
    body = textwrap.wrap(rest, width=120 - len(prefix), break_on_hyphens=False, break_long_words=False)
    return kept + [prefix + line for line in body]


def replace_lines(text, first, last, first_text, last_text, new_lines):
    lines = text.split('\n')
    assert lines[first - 1] == first_text, (first, lines[first - 1])
    assert lines[last - 1] == last_text, (last, lines[last - 1])
    block = '\n'.join(lines[first - 1:last]) + '\n'
    assert text.count(block) == 1, (first, last)
    lines[first - 1:last] = new_lines
    return '\n'.join(lines)


# (a) the verifier, v1 lines 112-117; lines 112-114 kept, the last sentence replaced and re-wrapped
sh1 = v1_sh.decode('utf-8')
old_a = sh1.split('\n')[111:117]
assert old_a[0].startswith('# The same traversal of that audit writes') and old_a[2].endswith(' The'), old_a
new_a = rewrap('# ', old_a[:2] + [old_a[2]], "stage's audit checks take every name from these identities, never from display "
               "text: the stream complete and well framed, the declarations distinct, every dependency one of propext, "
               "Classical.choice and Quot.sound, the 28 required targets present, the transcript byte for byte the "
               "records' texts, and each text's status the one that its dependency identities determine.")
# line 114 ends with " The": the new sentence continues on the next line, as in v1
sh2 = replace_lines(sh1, 112, 117, old_a[0], old_a[-1], new_a)
# (b) the inventory script, v1 lines 26-28: from the record's grammar to the end of the paragraph, re-wrapped
ka1 = v1_ka.decode('utf-8')
old_b = ka1.split('\n')[25:28]
assert old_b[0].startswith('-- `D i NAME d DEP_1 ... DEP_d TEXT` (the declaration, its d dependencies') and \
    old_b[2].startswith('-- script judges nothing'), old_b
new_b = rewrap('-- ', [], "`D i NAME d DEP_1 ... DEP_d TEXT` (the declaration, the d dependencies that collectAxioms returned, "
               "sorted by Name.lt, and the lower-case hexadecimal of the UTF-8 bytes of the record's text), then "
               "`end N SUM_d SUM_TEXT_BYTES`. Beyond the abort above, this script judges nothing: the verifier checks the "
               "stream, every identity and the transcript's bytes.")
ka2 = replace_lines(ka1, 26, 28, old_b[0], old_b[-1], new_b)
for path, data in ((V2_SH, sh2), (V2_KA, ka2)):
    with open(path, 'xb') as f:
        f.write(data.encode('utf-8'))
print('new lines (a):')
for l in new_a:
    print(f'  [{len(l):3d}] {l}')
print('new lines (b):')
for l in new_b:
    print(f'  [{len(l):3d}] {l}')
check(all(len(l) <= 120 for l in new_a + new_b), 'no new line longer than 120 characters')


def diff(a_path, b_path, a_label, b_label, out_name):
    r = subprocess.run(['diff', '-u', '--label', a_label, '--label', b_label, a_path, b_path], capture_output=True)
    assert r.returncode == 1, r
    with open(os.path.join(A, out_name), 'xb') as f:
        f.write(r.stdout)
    body = r.stdout.decode('utf-8').split('\n')
    added = [l[1:] for l in body if l.startswith('+') and not l.startswith('+++')]
    removed = [l[1:] for l in body if l.startswith('-') and not l.startswith('---')]
    hunks = sum(1 for l in body if l.startswith('@@'))
    print(f'{out_name}: {hunks} hunks, {len(added)} added, {len(removed)} removed')
    return added, removed


add, rem = diff(V1_SH, V2_SH, 'v1/verify_parity_repaired_v1.sh', 'v2/verify_parity_repaired_v2.sh', 'verifier_diff_v1_to_v2.txt')
check(all(l.startswith('#') for l in add + rem), 'verifier v1 -> v2: every added and removed line is a shell comment (#)')
add, rem = diff(V1_KA, V2_KA, 'v1/KernelAudit_repaired_v1.lean', 'v2/KernelAudit_repaired_v2.lean', 'kernelaudit_diff_v1_to_v2.txt')
check(all(l.startswith('--') for l in add + rem), 'inventory v1 -> v2: every added and removed line is a Lean comment (--)')
diff(P_SH, V2_SH, 'parent/verify_parity_06fc1f00.sh', 'repaired/verify_parity_repaired_v2.sh', 'verifier_diff_v2.txt')
diff(P_KA, V2_KA, 'parent/KernelAudit_06fc1f00.lean', 'repaired/KernelAudit_repaired_v2.lean', 'kernelaudit_diff_v2.txt')
r = subprocess.run(['sh', '-n', V2_SH], capture_output=True, text=True)
check(r.returncode == 0 and r.stderr == '', f'sh -n of the v2 verifier: exit {r.returncode}, stderr {r.stderr!r}')
lines = sh2.split('\n')
g0 = [i for i, l in enumerate(lines) if l == 'RESOLVED=$(python3 - "$ROOT" "$EVIDENCE" <<\'PY\'']
f0 = [i for i, l in enumerate(lines) if l == 'EVIDENCE="$EVIDENCE" python3 - <<\'PY\'']
check(len(g0) == 1 and len(f0) == 1, 'the two here-document openers occur once each')
for label, start in (('guard', g0[0]), ('final block', f0[0])):
    end = lines.index('PY', start + 1)
    src = '\n'.join(lines[start + 1:end]) + '\n'
    try:
        compile(src, f'<{label} here-document>', 'exec')
        ok = True
    except SyntaxError as e:
        ok = False
        print('  ', e)
    nonascii = sum(1 for ch in src if ord(ch) > 0x7e or (ord(ch) < 0x20 and ch != '\n'))
    check(ok and nonascii == 0, f'the {label} here-document (lines {start + 2}-{end}) compiles; characters outside '
          f'printable ASCII and LF: {nonascii}')
check(not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b', ka2) and not re.search(r'#eval|#reduce', ka2),
      'the v2 inventory script holds none of the words the stage\'s source scan forbids there')
for path in (V2_SH, V2_KA):
    b = open(path, 'rb').read()
    na = [i + 1 for i, l in enumerate(b.decode('utf-8').split('\n')) if any(ord(c) > 0x7e for c in l)]
    print(f'{path}: sha256 {sha(b)}; lines {b.count(bytes([10]))}; bytes {len(b)}; lines holding a non-ASCII character {na}')
print('RESULT: ' + ('ALL CHECKS MET' if not FAIL else f'{len(FAIL)} CHECK(S) FAILED'))
sys.exit(1 if FAIL else 0)
