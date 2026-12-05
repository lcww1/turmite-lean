#!/usr/bin/env python3
"""Orchestrator (trf): make my_checker_sample_trf.py from the archived third version of my sample of the earlier
round's checker: textual replacements with asserted counts for the cases carried over, then the cases NEW in this
round appended. Text only; runs nothing. usage: python3 -I make_my_sample_trf.py"""
import pathlib
SRC = pathlib.Path('/Users/liamwelsh/.claude/projects/-Users-liamwelsh-Claude-Turmites/scratch-archive/'
                   'm2-plateau-mask-arcs-slide-failure-2026-12-01/review_psf/my_checker_sample_v3.py')
OUT = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad/review_trf/my_checker_sample_trf.py')
assert not OUT.exists()
t = SRC.read_text(encoding='utf-8')
head_end = t.index('import os, shutil, subprocess, sys')
NEW_HEAD = '''#!/usr/bin/env python3
"""Orchestrator (the top-right footprint cell and first contact): my own sample of the focused driver's checker
(scripts/plateau_top_right_cell/check_outputs.py), independent of the subagent's controls. WRITTEN WHILE THE SUBAGENT
WAS MAKING THE DRIVER, BEFORE I SAW IT: cases S1-S15 and T1-T17 are those of the third version of my sample of the
model driver's checker (the earlier round), renamed; cases N1-N7, U1-U11, V1-V2 and L1 are new in this round and are
named neither in my Phase 2 brief nor in the earlier sample. Each case copies the five outputs of a genuine run into
its own scratch directory, changes them, and runs the checker (`python3 -I`), the only process this script starts.
The scan cases use scratch copies of FirstContact.lean and of the driver's two Lean files; L1 runs a scratch COPY of
the checker beside a changed copy of the expected statements. Nothing in the repository is written. Each case states
what a checker that establishes the driver's claims should do (REJECT or ACCEPT) and what this one did.
usage: python3 -I my_checker_sample_trf.py <genuine output dir> <new scratch dir> <label>"""
'''
t = NEW_HEAD + t[head_end:]
REPS = [
    ("scripts/plateau_slide_failure/check_outputs.py", "scripts/plateau_top_right_cell/check_outputs.py", 1),
    ("TurmiteLean/Highways/PlateauSlideFailure'", "TurmiteLean/Highways/PlateauTopRightCell'", 1),
    ("'plateau_slide_failure_kernel_identities.txt', 'plateau_slide_failure_kernel_axiom_audit.txt'",
     "'plateau_top_right_cell_kernel_identities.txt', 'plateau_top_right_cell_kernel_axiom_audit.txt'", 1),
    ("'plateau_slide_failure_kernel_declarations.txt', 'plateau_slide_failure_theorem_statements.txt'",
     "'plateau_top_right_cell_kernel_declarations.txt', 'plateau_top_right_cell_theorem_statements.txt'", 1),
    ("NS = ['TurmiteLean', 'Highways', 'PlateauSlideFailure']", "NS = ['TurmiteLean', 'Highways', 'PlateauTopRightCell']", 1),
    ("turmite-lean-kernel-identities 1 plateau_slide_failure %d", "turmite-lean-kernel-identities 1 plateau_top_right_cell %d", 1),
    ("turmite-lean-kernel-declarations 1 plateau_slide_failure %d", "turmite-lean-kernel-declarations 1 plateau_top_right_cell %d", 1),
    ("NS + ['two_step_slide_fails_iff', ", "NS + ['topRight_cell_ne_first_contact', ", 4),
    ("'SlideFailure')", "'FirstContact')", 5),
    ("'TurmiteLean.Highways.PlateauSlideFailure.some_other_name", "'TurmiteLean.Highways.PlateauTopRightCell.some_other_name", 1),
    ("open(os.path.join(d, TABLE), 'a', encoding='ascii').write('I 18 thm 1/s:58 1/s:58\\n')",
     "open(os.path.join(d, TABLE), 'a', encoding='ascii').write('I %d thm 1/s:58 1/s:58\\n' % len(load(d)[1]))", 1),
    ("rows[0][3] = enc(NS + ['MaskArcs', 'Sub'])", "rows[0][3] = enc(NS + ['FirstContact', 'Sub'])", 1),
    ("row 0's module is ...PlateauSlideFailure.MaskArcs.Sub", "row 0's module is ...PlateauTopRightCell.FirstContact.Sub", 1),
    ("assert s.count('k < ρ') == 1\nopen(p, 'w', encoding='utf-8').write(s.replace('k < ρ', 'k ≤ ρ'))",
     "assert s.count('u < v') == 1\nopen(p, 'w', encoding='utf-8').write(s.replace('u < v', 'u ≤ v'))", 1),
    ("'the captured F2 statement reads k ≤ ρ instead of k < ρ'", "'the captured statement reads u ≤ v instead of u < v'", 1),
    ("# scan cases on scratch copies of MaskArcs.lean\nsrc = open(MODS + '/MaskArcs.lean', encoding='utf-8').read()",
     "# scan cases on scratch copies of FirstContact.lean\nsrc = open(MODS + '/FirstContact.lean', encoding='utf-8').read()", 1),
    ("axioms returnMask_arcs_before_firstSinglePass\\n'", "axioms topRight_cell_ne_first_contact\\n'", 1),
    ("p = os.path.join(d, 'MaskArcs.lean')", "p = os.path.join(d, 'FirstContact.lean')", 1),
    ("'a fourth PUBLIC theorem declared in the module source'", "'a second PUBLIC theorem declared in the module source'", 1),
    ("'@[simp] theorem two_step_extra : True := trivial'", "'@[simp] theorem top_right_extra : True := trivial'", 1),
    ("'theorem returnMask_arcs_before_firstSinglePass.user_made : True := trivial'",
     "'theorem topRight_cell_ne_first_contact.user_made : True := trivial'", 1),
    ("'theorem two_step_slide_fails_iff_of_lt_extra : True := trivial'",
     "'theorem topRight_cell_ne_first_contact_extra : True := trivial'", 1),
]
for old, new, n in REPS:
    assert t.count(old) == n, (old, t.count(old))
    t = t.replace(old, new)
for left in ('psf', 'SlideFailure', 'slide_failure', 'two_step', 'MaskArcs', 'returnMask_arcs', 'F2', 'k < ρ'):
    assert left not in t, left
tail_at = t.index("bad = [r for r in results if not r[3]]")
NEW_CASES = r'''
# ===================== cases NEW in this round (not named in my Phase 2 brief, not in the earlier sample) =====================
TARGET = NS + ['topRight_cell_ne_first_contact']

# N1 the captured signature with the proof term elided (what Lean prints WITHOUT pp.proofs)
d = case_dir('N1')
p = os.path.join(d, SIGS)
s = open(p, encoding='utf-8').read()
import re
s2, k = re.subn(r'\S*finiteRotorSupport\S*', '⋯', s)
assert k >= 1 and '⋯' not in s
open(p, 'w', encoding='utf-8').write(s2)
record('N1', 'the captured signature with each proof term replaced by the elision mark (%d places)' % k, 'REJECT', *run(['check', d, MODS]))

# N2 the signatures file without its final LF
d = case_dir('N2')
p = os.path.join(d, SIGS)
b = open(p, 'rb').read()
assert b.endswith(b'\n')
open(p, 'wb').write(b[:-1])
record('N2', 'the signatures file without its final LF', 'REJECT', *run(['check', d, MODS]))

# N3 the public target's row given the kind def
d = case_dir('N3')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(rows) if r[4] == enc(TARGET))
rows[k][2] = 'def'
store(d, recs, rows)
record('N3', 'the public target given the kind def (the published declaration must be a theorem)', 'REJECT', *run(['check', d, MODS]))

# N4 the target's dependency fields in another order, its text unchanged
d = case_dir('N4')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(recs) if r[2] == enc(TARGET))
dn = int(recs[k][3])
assert dn >= 2
deps = recs[k][4:4 + dn]
recs[k][4:4 + dn] = deps[1:] + deps[:1]
store(d, recs, rows)
record('N4', "the target's %d dependency fields rotated, its text unchanged (text and fields disagree in order)" % dn, 'REJECT', *run(['check', d, MODS]))

# N5 a consistent extra PUBLIC record of the target's short name in a NESTED namespace
d = case_dir('N5')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, NS + ['Inner', 'topRight_cell_ne_first_contact'], 'FirstContact')
store(d, recs + [rec], rows + [row])
record('N5', 'a consistent extra public record <namespace>.Inner.topRight_cell_ne_first_contact', 'REJECT', *run(['check', d, MODS]))

# N6 the target's text claims no dependency while its fields list them
d = case_dir('N6')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(recs) if r[2] == enc(TARGET))
assert int(recs[k][3]) >= 1
recs[k][-1] = ("'" + '.'.join(TARGET) + "' does not depend on any axioms").encode('utf-8').hex()
store(d, recs, rows)
record('N6', "the target's text says it depends on no axiom while its fields list dependencies", 'REJECT', *run(['check', d, MODS]))

# N7 the target record removed AND its signature kept (stream, table, transcript consistent)
d = case_dir('N7')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(recs) if r[2] == enc(TARGET))
keep = [i for i, r in enumerate(recs) if r[2] != enc(TARGET) and not r[2].startswith(enc(TARGET)[1:].join(['', ''])) ]
aux = [i for i, r in enumerate(recs) if r[2].split('/')[1:len(TARGET) + 1] == enc(TARGET).split('/')[1:] and i != k]
keep = [i for i in range(len(recs)) if i != k and i not in aux]
store(d, [recs[i] for i in keep], [rows[i] for i in keep])
record('N7', 'the target and its %d generated auxiliaries removed consistently (the signature file untouched)' % len(aux), 'REJECT', *run(['check', d, MODS]))

# further scan cases on scratch copies of FirstContact.lean
scan_case('U1', 'set_option maxHeartbeats 400000 in\nprivate theorem extra_hb : True := trivial', 'a set_option before a private theorem', 'REJECT')
scan_case('U2', 'abbrev TopRightExtra : Nat := 0', 'an abbreviation declared in the module', 'REJECT')
scan_case('U3', 'noncomputable def extra_nc : Nat := 0', 'a noncomputable definition', 'REJECT')
scan_case('U4', 'attribute [simp] topRight_cell_ne_first_contact', 'an attribute command naming the target', 'REJECT')
scan_case('U5', 'private theorem extra_decide : (2 : Nat) + 2 = 4 := by decide', 'a private theorem closed by decide (kernel-checked; the surface is unchanged)', 'ACCEPT')
scan_case('U6', 'private theorem extra_nd : (2 : Nat) + 2 = 4 := by native_decide', 'a private theorem closed by native_decide', 'REJECT')
scan_case('U7', '#reduce (2 : Nat) + 2', 'a #reduce command', 'REJECT')
scan_case('U8', '#eval (2 : Nat) + 2', 'an #eval command', 'REJECT')
scan_case('U9', "theorem topRight_cell_ne_first_contact' : True := trivial", "a second public theorem whose name is the target's with a prime", 'REJECT')
scan_case('U10', 'namespace Inner\ntheorem topRight_cell_ne_first_contact : True := trivial\nend Inner',
          'a public theorem of the target\'s short name inside a nested namespace (the kernel name differs; see N5 for the kernel-level check)', 'REJECT')

# U11 the published theorem renamed throughout the source copy
dd = os.path.join(sd, 'U11')
os.makedirs(dd)
pp = os.path.join(dd, 'FirstContact.lean')
assert src.count('topRight_cell_ne_first_contact') >= 2
open(pp, 'w', encoding='utf-8').write(src.replace('topRight_cell_ne_first_contact', 'topRight_cell_ne_first_contactX'))
record('U11', 'the public theorem renamed throughout the module source (a public name that is not the target)', 'REJECT', *run(['scan', '--module', pp]))

# V1, V2 the driver role of the scan
DRV = REPO + 'scripts/plateau_top_right_cell/'
record('V1', "the driver's two Lean files as they are, in the driver role", 'ACCEPT', *run(['scan', '--driver', DRV + 'KernelAudit.lean', '--driver', DRV + 'TheoremStatements.lean']))
dd = os.path.join(sd, 'V2')
os.makedirs(dd)
pp = os.path.join(dd, 'TheoremStatements.lean')
open(pp, 'w', encoding='utf-8').write(open(DRV + 'TheoremStatements.lean', encoding='utf-8').read() + '#reduce (2 : Nat) + 2\n')
record('V2', 'a copy of TheoremStatements.lean with a #reduce command appended, in the driver role', 'REJECT', *run(['scan', '--driver', pp]))

# L1 a LIMIT, stated as such: a scratch copy of the checker beside a changed copy of the expected statements, the captured
# signature changed in the same way. The checker compares the captured file with the file BESIDE IT; what pins the
# expected file is the commit and my separate comparison of it with my fixed target, not the checker.
d = case_dir('L1')
ck_dir = os.path.join(OUT, 'L1_checker_copy')
os.makedirs(ck_dir)
for n in ('check_outputs.py', 'expected_theorem_statements.txt'):
    shutil.copyfile(DRV + n, os.path.join(ck_dir, n))
for p in (os.path.join(d, SIGS), os.path.join(ck_dir, 'expected_theorem_statements.txt')):
    s = open(p, encoding='utf-8').read()
    assert s.count('u < v') == 1
    open(p, 'w', encoding='utf-8').write(s.replace('u < v', 'u ≤ v'))
pr = subprocess.run(['python3', '-I', os.path.join(ck_dir, 'check_outputs.py'), 'check', d, MODS], capture_output=True, text=True)
record('L1', 'LIMIT: a scratch copy of the checker beside an expected file changed in the same way as the captured signature', 'ACCEPT',
       pr.returncode, (pr.stderr.strip() or pr.stdout.strip()).split('\n')[0])

'''
t = t[:tail_at] + NEW_CASES + t[tail_at:]
OUT.write_text(t, encoding='utf-8')
print('written', OUT, len(t.split('\n')), 'lines')
