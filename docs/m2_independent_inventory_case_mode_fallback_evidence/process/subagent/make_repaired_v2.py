#!/usr/bin/env python3
"""make_repaired_v2.py -- Phase 2, step 2 of brief_iif_phase2.md: the SECOND VERSIONS, made from the frozen v1 files by
exact replacements (each old text occurring exactly once): the verifier (G1, G2, V1) and the driver (D1, D2); the diffs
v1 -> v2 and parent -> v2; the checks of Phase 1 again and the two new checks of the brief.

Usage: python3 -I make_repaired_v2.py TAG
  TAG v2    the files of record: A/verify_parity_repaired_v2.sh, A/KernelReference_v2.lean, A/verifier_diff_v1_to_v2.txt,
            A/driver_diff_v1_to_v2.txt, A/verifier_diff_v2.txt, A/driver_newfile_diff_v2.txt
  TAG devN  DEVELOPMENT only: the same file names inside the new folder A/devN_v2/
Every output is opened with 'x' (never overwritten). Reads: A's v1 files, OPEN's parent verifier and producer, and the
repository's scripts/plateau_terminal_sliding/KernelAudit.lean (read only, to show the producer is unchanged). Child
processes: sh -n and diff -u (read only). The guard's f-strings are evaluated here on sample values (string formatting
only); no verifier, no Lean. This file is ASCII; its only backslashes are the escaped quotes of a few string literals
(the texts it writes hold none: every replacement text is checked to hold no backslash).
"""
import ast, difflib, hashlib, os, re, subprocess, sys

A = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
OPEN = os.path.join(os.path.dirname(A), 'iif_inputs_open')
REPO = '/Users/liamwelsh/Claude/turmite-lean'
TAG = sys.argv[1] if len(sys.argv) == 2 else ''
assert TAG == 'v2' or re.fullmatch('dev[0-9]+', TAG), 'usage: make_repaired_v2.py v2|devN'
OUT = A if TAG == 'v2' else os.path.join(A, TAG + '_v2')
if OUT != A:
    os.makedirs(OUT)
V1_SH, V1_DRV = os.path.join(A, 'verify_parity_repaired_v1.sh'), os.path.join(A, 'KernelReference_v1.lean')
V2_SH, V2_DRV = os.path.join(OUT, 'verify_parity_repaired_v2.sh'), os.path.join(OUT, 'KernelReference_v2.lean')
PARENT_SH, PARENT_KA = os.path.join(OPEN, 'verify_parity_ccf81af0.sh'), os.path.join(OPEN, 'KernelAudit_ccf81af0.lean')
D_SH12, D_DRV12 = os.path.join(OUT, 'verifier_diff_v1_to_v2.txt'), os.path.join(OUT, 'driver_diff_v1_to_v2.txt')
D_SHP2, D_DRVN = os.path.join(OUT, 'verifier_diff_v2.txt'), os.path.join(OUT, 'driver_newfile_diff_v2.txt')
for p in (V2_SH, V2_DRV, D_SH12, D_DRV12, D_SHP2, D_DRVN):
    assert not os.path.lexists(p), p + ' exists already'
FAILS = []
NL = chr(10)
BS = chr(92)


def check(ok, what, detail=''):
    print(('PASS ' if ok else 'FAIL ') + what + ((' (' + detail + ')') if detail else ''), flush=True)
    if not ok:
        FAILS.append(what)
    return ok


def sha(b):
    return hashlib.sha256(b).hexdigest()


v1sh, v1drv, psh = (open(p, 'rb').read() for p in (V1_SH, V1_DRV, PARENT_SH))
check(sha(v1sh) == '2bb8d622746af86203129206567c6f08f03648cec9add43853ab4fde7f3f8a16', 'v1 verifier is the Phase 1 file')
check(sha(v1drv) == '6b9c1260d19d44ae35fc3048db811530006fc4f4cee98bba50c5cce2737f11e7', 'v1 driver is the Phase 1 file')
check(sha(psh) == '11a31169c071babbbefc48ac6b5ac2e8b9ad7bfec20c3feb4f63759c566c658c', 'the parent verifier is that of ccf81af0')

# ----------------------------------------------------------------------------------------------- the verifier (v1)
H_OLD = """# followed) has three outcomes (F1): found, with its device and inode; absent, the error ENOENT and no other; failed,
# any other error (EIO, EACCES, ...), which is never read as an absent entry. The lookups of docs/F and docs/N decide
# (F3): both found, the same entry exactly when device and inode agree; one found and the other absent, different
# entries; either failed, the file system gave no answer for the pair, which is treated as an unknown case mode is
# treated (E3); both absent, the case mode of docs/ decides, established by read-only queries alone (no entry is
# created):
"""
H_NEW = """# followed) has three outcomes (L1): found, with its device and inode; absent, the error ENOENT and no other; failed,
# any other error (EIO, EACCES, ...), which is never read as an absent entry. The lookups of docs/F and docs/N decide
# (L2): both found, the same entry exactly when device and inode agree; one found and the other absent, different
# entries; either failed, the file system gave no answer for the pair, and F is refused exactly when it agrees with N
# after canonical decomposition and case folding, the refusal naming the lookup that failed and its error (it does
# not say that the case mode is unknown); both absent, the case mode of docs/ decides, established by read-only
# queries alone (no entry is created):
"""
HF_OLD = """the documented read-only fallback
# (F2): the first entry of docs/ (sorted) whose name holds an ASCII letter, and no later one, is looked up itself,
"""
HF_NEW = """the documented read-only fallback:
# the first entry of docs/ (sorted) whose name holds an ASCII letter, and no later one, is looked up itself,
"""
HE_OLD = """# unknown, or a failed lookup of the pair: that same comparison decides, so an ambiguous spelling of a reserved name is
"""
HE_NEW = """# unknown: that same comparison decides, so an ambiguous spelling of a reserved name is
"""
V1_SENTENCE = ('It is independent in its inputs, not in its implementation: it runs on the same toolchain and the same '
               'built modules as the audit script and calls the same library functions (Name.toString, Name.lt and '
               'collectAxioms, which for an imported constant returns the list that Lean stored in the built module '
               'where one is stored).')
U_OLD = """# with the live count. It writes nothing.
"""
U_NEW = """# with the live count. It writes nothing. It is independent in its inputs, not in its implementation: it runs on the
# same toolchain and the same built modules as the audit script and calls the same library functions (Name.toString,
# Name.lt and collectAxioms, which for an imported constant returns the list that Lean stored in the built module
# where one is stored).
"""
C_OLD = """# N would name the same entry of docs/. (F1) entry() looks docs/X up with lstat (no final link followed) and answers
# ('found', device, inode), ('absent',) for the error ENOENT and no other, or ('failed', errno) for any other error
# (EIO, EACCES, ...): a failed lookup is never read as an absent entry. (F3) For F and N: both found, the same entry
# exactly when device and inode agree; one found and the other absent, different entries; either failed, the file
# system gave no answer for the pair, which is treated as an unknown mode is treated (E3); both absent, the case mode
"""
C_NEW = """# N would name the same entry of docs/. (L1) entry() looks docs/X up with lstat (no final link followed) and answers
# ('found', device, inode), ('absent',) for the error ENOENT and no other, or ('failed', errno) for any other error
# (EIO, EACCES, ...): a failed lookup is never read as an absent entry. (L2) For F and N: both found, the same entry
# exactly when device and inode agree; one found and the other absent, different entries; either failed, the file
# system gave no answer for the pair, and F is refused exactly when it agrees with N after canonical decomposition
# and case folding, the refusal naming the lookup that failed and its error (it does not say that the case mode is
# unknown); both absent, the case mode
"""
CF_OLD = '# (E2, F2) The documented read-only fallback:'
CF_NEW = '# (E2) The documented read-only fallback:'
CE_OLD = """# over-protect. Unknown, or a failed lookup of the pair: the same comparison protects -- F is refused exactly when it
"""
CE_NEW = """# over-protect. Unknown: the same comparison protects -- F is refused exactly when it
"""
L_OLD = """    there = entry(other)
    unknown = False
    if here[0] == 'failed' or there[0] == 'failed':
        unknown = True
        same = (unicodedata.normalize('NFD', first).casefold() == unicodedata.normalize('NFD', other).casefold())
    elif here[0] == 'found' or there[0] == 'found':
        same = here == there
    else:
        mode = docs_case_mode() if mode is None else mode
        unknown = mode == 'unknown'
        same = mode != 'sensitive' and (unicodedata.normalize('NFD', first).casefold()
                                         == unicodedata.normalize('NFD', other).casefold())
    if same and unknown:
        refuse(f'{dest!r} resolves to {resolved}, at or beneath docs/{first}, which may name the same entry of docs/ as '
               f'the reserved archive name {name} (name equivalence in docs/: the case mode of docs/ could not be '
               'established, and the two spellings agree after case folding); these archives are preserved '
               'byte-for-byte')
"""
L_NEW = """    there = entry(other)
    reason = None
    if here[0] == 'failed' or there[0] == 'failed':
        culprit, code = (first, here[1]) if here[0] == 'failed' else (other, there[1])
        reason = (f'the lookup of docs/{culprit} failed ({errno.errorcode.get(code, code)}), so the file system did '
                  'not say whether the two name the same entry')
        same = (unicodedata.normalize('NFD', first).casefold() == unicodedata.normalize('NFD', other).casefold())
    elif here[0] == 'found' or there[0] == 'found':
        same = here == there
    else:
        mode = docs_case_mode() if mode is None else mode
        if mode == 'unknown':
            reason = 'the case mode of docs/ could not be established'
        same = mode != 'sensitive' and (unicodedata.normalize('NFD', first).casefold()
                                         == unicodedata.normalize('NFD', other).casefold())
    if same and reason:
        refuse(f'{dest!r} resolves to {resolved}, at or beneath docs/{first}, which may name the same entry of docs/ as '
               f'the reserved archive name {name} (name equivalence in docs/: {reason}, and the two spellings agree '
               'after case folding); these archives are preserved byte-for-byte')
"""
SH_REPL = [('G2 header comment: (L1), (L2) and the failed lookup of the pair', H_OLD, H_NEW),
           ('G2 header comment: "fallback:" (no F2)', HF_OLD, HF_NEW),
           ('G2 header comment: E3 for the unknown mode alone', HE_OLD, HE_NEW),
           ('V1 the usage paragraph on V7: the limit of the independence', U_OLD, U_NEW),
           ('G2 code comment: (L1), (L2) and the failed lookup of the pair', C_OLD, C_NEW),
           ('G2 code comment: "(E2)" (no F2)', CF_OLD, CF_NEW),
           ('G2 code comment: E3 for the unknown mode alone', CE_OLD, CE_NEW),
           ('G1 the loop: a refusal reason of its own for a failed lookup of the pair', L_OLD, L_NEW)]

# ----------------------------------------------------------------------------------------------- the driver (v1)
D2_OLD = """-- encoding helpers and its own traversal, in its own process.
"""
D2_NEW = """-- encoding helpers and its own traversal, in its own process.
-- It is independent in its inputs, not in its implementation: it runs on the same toolchain and the same built
-- modules as KernelAudit.lean and calls the same library functions (Name.toString, Name.lt and collectAxioms, which
-- for an imported constant returns the list that Lean stored in the built module where one is stored).
"""
D1_OLD = 's!"The delivered transcript is not the required one either: its first difference is at byte offset {'
D1_NEW = 's!"The delivered transcript is not the one this environment requires: its first difference is at byte offset {'
DRV_REPL = [('D2 the header comment: the limit of the independence', D2_OLD, D2_NEW),
            ('D1 the transcript status sentence without "either"', D1_OLD, D1_NEW)]


def apply(text, repl, what):
    for label, old, new in repl:
        check(old.isascii() and new.isascii() and BS not in old + new, f'{what}: "{label}": both texts ASCII, no backslash')
        check(text.count(old) == 1, f'{what}: "{label}": the old text occurs exactly once', f'{text.count(old)}')
        text = text.replace(old, new, 1)
    return text


v2sh_text = apply(v1sh.decode('utf-8'), SH_REPL, 'verifier')
v2drv_text = apply(v1drv.decode('ascii'), DRV_REPL, 'driver')
v2sh, v2drv = v2sh_text.encode('utf-8'), v2drv_text.encode('ascii')
with open(V2_SH, 'xb') as f:
    f.write(v2sh)
with open(V2_DRV, 'xb') as f:
    f.write(v2drv)
for p, b in ((V2_SH, v2sh), (V2_DRV, v2drv)):
    print(f'wrote {p}: {len(b)} bytes, {b.count(b"x"[:0] + NL.encode())} lines, sha256 {sha(b)}')

# ----------------------------------------------------------------------------------------------- checks: verifier
L2 = v2sh_text.split(NL)
L1 = v1sh.decode('utf-8').split(NL)
LP = psh.decode('utf-8').split(NL)
check(sorted({c for c in v2sh_text if ord(c) > 127}) == sorted({c for c in psh.decode('utf-8') if ord(c) > 127}),
      'the verifier is UTF-8 with exactly the parent\'s non-ASCII characters')
long_comments = [i + 1 for i, l in enumerate(L2) if l.lstrip().startswith('#') and len(l) > 120]
check(not long_comments, 'no comment line of v2 is longer than 120 characters', f'{long_comments}')
for lab in ('(F1)', '(F2)', '(F3)', 'F2)', '(F2', 'F2:', 'treated as an unknown', 'unknown, or a failed lookup',
            'Unknown, or a failed lookup'):
    check(lab not in v2sh_text, f'v2 no longer holds {lab!r}', f'{v2sh_text.count(lab)}')
check(v2sh_text.count('(L1)') == 2 and v2sh_text.count('(L2)') == 2, 'v2 holds (L1) twice and (L2) twice')
usage = ' '.join(l[2:] for l in L2[126:140] if l.startswith('# '))
check(V1_SENTENCE in usage, 'V1: the usage paragraph holds the sentence of the brief verbatim')


def heredocs(lines):
    g0 = [i for i, l in enumerate(lines) if l.startswith('RESOLVED=$(python3 - ') and l.endswith("<<'PY'")]
    f0 = [i for i, l in enumerate(lines) if l == 'EVIDENCE="$EVIDENCE" python3 - <<' + "'PY'"]
    assert len(g0) == 1 and len(f0) == 1, (g0, f0)
    g1, f1 = lines.index('PY', g0[0] + 1), lines.index('PY', f0[0] + 1)
    return (g0[0], g1), (f0[0], f1)


(pg, pf), (vg, vf) = heredocs(LP), heredocs(L2)
(g1a, g1b), _ = heredocs(L1)
guard_p, guard_2 = NL.join(LP[pg[0] + 1:pg[1]]) + NL, NL.join(L2[vg[0] + 1:vg[1]]) + NL
guard_1 = NL.join(L1[g1a + 1:g1b]) + NL
final_2 = NL.join(L2[vf[0] + 1:vf[1]]) + NL
check(sum(1 for l in L2 if l == 'PY') == 2, 'v2 holds two Python here-documents (parent 2)',
      f'{sum(1 for l in LP if l == "PY")}')
for nm, src in (('guard', guard_2), ('final block', final_2)):
    try:
        compile(src, nm, 'exec')
        ok = True
    except SyntaxError as e:
        ok = False
        print('   ', e)
    check(ok and src.isascii(), f'the v2 {nm} here-document compiles ({src.count(NL)} lines) and is ASCII')
pblock = (NL.join(LP[334:576]) + NL).encode('utf-8')
vblock = (NL.join(L2[vf[0]:vf[1] + 1]) + NL).encode('utf-8')
check(pblock == vblock, f'the v2 final block (its lines {vf[0] + 1}-{vf[1] + 1}, with its opening line) is byte-identical '
      'to the parent\'s lines 335-576', f'sha256 {sha(vblock)} vs {sha(pblock)}')
r = subprocess.run(['sh', '-n', V2_SH], capture_output=True)
check(r.returncode == 0 and r.stderr == b'', 'sh -n on v2', f'exit {r.returncode}, stderr {r.stderr!r}')

# the v1 -> v2 diff of the verifier: outside the loop over the reserved names, comment lines only
def loop_range(lines):
    s = lines.index('here, mode = entry(first), None') + 1
    assert lines[s] == 'for name in historical:'
    return s, lines.index('print(resolved)')


(l1s, l1e), (l2s, l2e) = loop_range(L1), loop_range(L2)
inside, outside_bad, outside_comment = 0, [], 0
for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(a=L1, b=L2, autojunk=False).get_opcodes():
    if tag == 'equal':
        continue
    if l1s <= i1 and i2 <= l1e and l2s <= j1 and j2 <= l2e:
        inside += (i2 - i1) + (j2 - j1)
        continue
    for l in L1[i1:i2] + L2[j1:j2]:
        if l.lstrip().startswith('#'):
            outside_comment += 1
        else:
            outside_bad.append(l)
check(not outside_bad, 'NEW: outside the loop of G1, the v1 -> v2 diff of the verifier touches comment lines only',
      f'{outside_comment} comment lines outside the loop, {inside} changed lines inside it; non-comment outside: {outside_bad}')
check(NL.join(L2[l2s:l2e]) == NL.join(L1[l1s:l1e]).replace(L_OLD.rstrip(NL), L_NEW.rstrip(NL), 1),
      'inside the loop, the v1 -> v2 change is exactly the G1 replacement')
ta, tb = ast.parse(guard_1), ast.parse(guard_2)
for fn in ('entry', 'docs_case_mode'):
    seg = lambda tree, src: [ast.get_source_segment(src, n) for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == fn]
    check(seg(ta, guard_1) == seg(tb, guard_2) and len(seg(tb, guard_2)) == 1, f'{fn}() stays exactly as in v1')

# the unknown-mode refusal: the parent's f-string and v2's give the same bytes for the same values
tp = ast.parse(guard_p)


def refuse_calls(tree):
    return [n for n in ast.walk(tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'refuse']


p_unknown = [c for c in refuse_calls(tp) if 'could not be' in ast.get_source_segment(guard_p, c)]
v_reason = [c for c in refuse_calls(tb) if any(isinstance(v, ast.FormattedValue) and isinstance(v.value, ast.Name)
                                               and v.value.id == 'reason' for v in ast.walk(c.args[0]))]
reason_consts = [n.value.value for n in ast.walk(tb) if isinstance(n, ast.Assign) and len(n.targets) == 1
                 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == 'reason'
                 and isinstance(n.value, ast.Constant) and isinstance(n.value.value, str)]
check(len(p_unknown) == 1 and len(v_reason) == 1 and reason_consts == ['the case mode of docs/ could not be established'],
      'the parent has one unknown-mode refusal; v2 one refusal with {reason} and one constant reason, the unknown-mode one',
      f'{len(p_unknown)}, {len(v_reason)}, {reason_consts}')
weird = chr(39) + chr(34) + NL + '{x}%s' + BS + chr(0x212A) + chr(0x2028) + chr(0xBB)
samples = [dict(dest='docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE',
                resolved='/private/tmp/replica/docs/M6_COLLISION_PAPER_SCRATCH_ARCHIVE',
                first='M6_COLLISION_PAPER_SCRATCH_ARCHIVE', name='docs/m6_collision_paper_scratch_archive'),
           dict(dest='docs/' + weird + '/child', resolved='/tmp/' + weird, first=weird, name='docs/parity_certificate_evidence'),
           dict(dest='', resolved='', first='', name='')]
same_all = True
for s in samples:
    pv = eval(compile(ast.Expression(p_unknown[0].args[0]), 'parent', 'eval'), {'__builtins__': {}}, dict(s))
    vv = eval(compile(ast.Expression(v_reason[0].args[0]), 'v2', 'eval'), {'__builtins__': {}},
              dict(s, reason=reason_consts[0]))
    same_all = same_all and pv.encode('utf-8') == vv.encode('utf-8')
check(same_all, 'NEW: the parent\'s unknown-mode refusal f-string and v2\'s produce the same bytes for the same dest, '
      'resolved, first and name', f'{len(samples)} samples, among them quotes, LF, braces, a backslash, U+212A, U+2028, U+00BB')
p_known = [ast.get_source_segment(guard_p, c) for c in refuse_calls(tp) if 'which would name' in ast.get_source_segment(guard_p, c)]
v_known = [ast.get_source_segment(guard_2, c) for c in refuse_calls(tb) if 'which would name' in ast.get_source_segment(guard_2, c)]
check(len(p_known) == 1 and p_known == v_known, 'the name-equivalence (KNOWN) refusal is the parent\'s, byte for byte')
lookup = [c for c in refuse_calls(tb) if c is v_reason[0]]
check(len(refuse_calls(tb)) == len(refuse_calls(tp)), 'v2 has as many refuse() calls as the parent',
      f'{len(refuse_calls(tb))} vs {len(refuse_calls(tp))}')

# ----------------------------------------------------------------------------------------------- checks: driver
check(v2drv.isascii(), 'driver: ASCII only')
check(bytes([13]) not in v2drv and v2drv.endswith(NL.encode()) and not v2drv.endswith((NL + NL).encode()),
      'driver: LF only, ends with exactly one LF')
check(BS.encode() not in v2drv and bytes([9]) not in v2drv, 'driver: no backslash and no tab')
plines = psh.decode('utf-8').split(NL)
pat_lines = [l for l in plines[455:466] if "re.search(r'" in l]
pats = [l.split("re.search(r'", 1)[1].split("', text)", 1)[0] for l in pat_lines]
check(len(pats) == 3 and 'axiom' in pats[0] and pats[2] == '#eval|#reduce', 'the scan patterns read from the parent\'s '
      'lines 456-466 (words for every file but KernelAudit.lean, words for KernelAudit.lean, #eval/#reduce)', f'{pats}')
check(not re.search(pats[0], v2drv_text), 'driver: scan pattern 1 of the parent (forbidden words) finds nothing')
check(not re.search(pats[2], v2drv_text), 'driver: scan pattern 2 of the parent (#eval, #reduce) finds nothing')
imports = [l for l in v2drv_text.split(NL) if l.startswith('import ')]
check(imports == ['import TurmiteLean.Highways.PlateauTerminalSliding.Terminal', 'import Lean'],
      'driver: imports exactly TurmiteLean.Highways.PlateauTerminalSliding.Terminal and Lean', f'{imports}')
check('not the required one either' not in v2drv_text and v2drv_text.count(D1_NEW) == 1 and ' either:' not in v2drv_text,
      'D1: the status sentence reads "...is not the one this environment requires: its first difference is at byte '
      'offset N." and "either" is gone from it')
d2 = ' '.join(l[3:] for l in v2drv_text.split(NL)[3:12] if l.startswith('-- '))
check('It is independent in its inputs, not in its implementation:' in d2 and 'collectAxioms, which for an imported '
      'constant returns the list that Lean stored in the built module where one is stored).' in d2,
      'D2: the header comment holds the sentence with V1\'s content')
D1L, D2L = v1drv.decode('ascii').split(NL), v2drv_text.split(NL)
changed = [(t, D1L[i1:i2], D2L[j1:j2]) for t, i1, i2, j1, j2 in
           difflib.SequenceMatcher(a=D1L, b=D2L, autojunk=False).get_opcodes() if t != 'equal']
check(len(changed) == 2 and changed[0][0] == 'insert' and len(changed[0][2]) == 3 and changed[1][0] == 'replace'
      and len(changed[1][1]) == 1 and len(changed[1][2]) == 1, 'the driver v1 -> v2 changes are exactly D2 (three comment '
      'lines inserted) and D1 (one line replaced)', f'{[(t, len(a), len(b)) for t, a, b in changed]}')
run_cmd = [i + 1 for i, l in enumerate(D2L) if l == 'run_cmd do']
check(len(run_cmd) == 1, f'the driver\'s run_cmd is on line {run_cmd} (v1: 307)')
ka_repo = open(os.path.join(REPO, 'scripts', 'plateau_terminal_sliding', 'KernelAudit.lean'), 'rb').read()
check(ka_repo == open(PARENT_KA, 'rb').read(), 'the producer is NOT changed: the parent copy and the repository\'s '
      'working file are byte-identical')

# ----------------------------------------------------------------------------------------------- the diffs
def udiff(a, b, la, lb, out, newfile=False):
    argv = ['diff', '-u'] + (['-N'] if newfile else []) + ['--label', la, '--label', lb, a, b]
    r = subprocess.run(argv, capture_output=True)
    with open(out, 'xb') as f:
        f.write(r.stdout)
    t = r.stdout.decode('utf-8').split(NL)
    hunks = sum(1 for l in t if l.startswith('@@'))
    plus = sum(1 for l in t if l.startswith('+') and not l.startswith('+++'))
    minus = sum(1 for l in t if l.startswith('-') and not l.startswith('---'))
    check(r.returncode == 1 and r.stderr == b'', f'diff -u of {la} and {lb}: exit 1; {out}: {len(r.stdout)} bytes, '
          f'{r.stdout.count(NL.encode())} lines, {hunks} hunks, +{plus} -{minus}')


udiff(V1_SH, V2_SH, 'v1/scripts/verify_parity.sh', 'v2/scripts/verify_parity.sh', D_SH12)
udiff(V1_DRV, V2_DRV, 'v1/scripts/plateau_terminal_sliding/KernelReference.lean',
      'v2/scripts/plateau_terminal_sliding/KernelReference.lean', D_DRV12)
udiff(PARENT_SH, V2_SH, 'parent/scripts/verify_parity.sh', 'repaired/scripts/verify_parity.sh', D_SHP2)
udiff('/dev/null', V2_DRV, '/dev/null', 'repaired/scripts/plateau_terminal_sliding/KernelReference.lean', D_DRVN,
      newfile=True)
print('RESULT: ' + ('ALL CHECKS PASS' if not FAILS else f'{len(FAILS)} CHECKS FAIL: {FAILS}'))
sys.exit(0 if not FAILS else 1)
