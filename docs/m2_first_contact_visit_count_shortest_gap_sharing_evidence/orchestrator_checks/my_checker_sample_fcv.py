#!/usr/bin/env python3
"""Orchestrator (fcv, first-contact visit counts and sharing at v = u + rho + 3): my own sample of the focused
driver's checker (scripts/plateau_first_contact_visit_count/check_outputs.py), independent of the subagent's controls.
MADE BEFORE I SAW THE DRIVER OR ANY OF ITS OUTPUTS (on 2026-12-09, after the Phase 2 brief was sent and while the
subagent was writing the driver): it is my sample of the previous Lean round's checker with names replaced by
make_my_sample_fcv.py. The "first target" is firstContact_later_visits_pos of the module VisitCount (the first of the
EIGHT targets); the "sixth target" is topRight_cell_shares_iff_onGamma_succ of the module ShortestGap (the first of that
module's three; it stands where the previous round's sample had its second target). In the cases that cut the
captured signatures in two (split_blocks), the "first part" is the five blocks of the module VisitCount and the
"second part" the three blocks of the module ShortestGap, so a case that doubles or swaps the parts changes the number
or the order of the eight blocks. S12 and L1 change the FIRST of the eight places `u < v`; X5 changes the first
`∃ y b` of the second part. Each case copies the five outputs of a genuine run into its own scratch directory,
changes them, and runs the checker (`python3 -I`), the only process this script starts. L1 runs a scratch COPY of the
checker beside a changed copy of the expected statements. Nothing in the repository is written. Each case states what
a checker that establishes the driver's claims should do (REJECT or ACCEPT) and what this one did.
AFTER its first run (on the development outputs, 2026-12-09) the descriptive labels of six cases (T1, U9, X2, X3, X6, X7),
which still described a sample with two targets, were reworded; no code and no expectation changed (the as-run file
is kept beside this one with the suffix .r0_as_run_on_dev1_six_stale_labels).
usage: python3 -I my_checker_sample_fcv.py <genuine output dir> <new scratch dir> <label>"""
import os, shutil, subprocess, sys

REPO = '/Users/liamwelsh/Claude/turmite-lean/'
CK = REPO + 'scripts/plateau_first_contact_visit_count/check_outputs.py'
MODS = REPO + 'TurmiteLean/Highways/PlateauFirstContactVisitCount'
GEN, OUT, LABEL = sys.argv[1], sys.argv[2], sys.argv[3]
assert os.path.isdir(GEN) and not os.path.exists(OUT)
os.makedirs(OUT)
STREAM, TRANS, TABLE, SIGS = ('plateau_first_contact_visit_count_kernel_identities.txt', 'plateau_first_contact_visit_count_kernel_axiom_audit.txt',
                              'plateau_first_contact_visit_count_kernel_declarations.txt', 'plateau_first_contact_visit_count_theorem_statements.txt')
NS = ['TurmiteLean', 'Highways', 'PlateauFirstContactVisitCount']


def enc(parts):
    out = []
    for p in parts:
        out.append('n:%d' % p if isinstance(p, int) else 's:' + p.encode('utf-8').hex())
    return '/'.join([str(len(out))] + out)


def load(d):
    s = open(os.path.join(d, STREAM), encoding='ascii').read().split('\n')[:-1]
    t = open(os.path.join(d, TABLE), encoding='ascii').read().split('\n')[:-1]
    return s[1:-1], t[1:-1]


def store(d, recs, rows, transcript=None):
    """Write stream, table and transcript consistently from record field lists and row field lists."""
    recs = [['D', str(i)] + r[2:] for i, r in enumerate(recs)]
    rows = [['I', str(i)] + r[2:] for i, r in enumerate(rows)]
    texts = [bytes.fromhex(r[-1]) for r in recs]
    dep_total = sum(int(r[3]) for r in recs)
    with open(os.path.join(d, STREAM), 'w', encoding='ascii') as f:
        f.write('\n'.join(['turmite-lean-kernel-identities 1 plateau_first_contact_visit_count %d' % len(recs)] + [' '.join(r) for r in recs]
                          + ['end %d %d %d' % (len(recs), dep_total, sum(len(x) for x in texts))]) + '\n')
    with open(os.path.join(d, TABLE), 'w', encoding='ascii') as f:
        f.write('\n'.join(['turmite-lean-kernel-declarations 1 plateau_first_contact_visit_count %d' % len(rows)] + [' '.join(r) for r in rows]
                          + ['end %d' % len(rows)]) + '\n')
    with open(os.path.join(d, TRANS), 'wb') as f:
        f.write(transcript if transcript is not None else b''.join(x + b'\n' for x in texts))


def case_dir(name):
    d = os.path.join(OUT, name)
    shutil.copytree(GEN, d)
    return d


def run(args):
    p = subprocess.run(['python3', '-I', CK] + args, capture_output=True, text=True)
    first = (p.stderr.strip() or p.stdout.strip()).split('\n')[0]
    return p.returncode, first


results = []


def record(name, what, want, code, first):
    got = 'ACCEPT' if code == 0 else 'REJECT'
    results.append((name, want, got, want == got))
    print('%-4s %-6s wanted, got %-6s (exit %d) %s | %s\n       %s' % (name, want, got, code, 'as wanted' if want == got else '** NOT as wanted **', what, first[:230]))


def new_record(recs, rows, parts, module_stem, kind='thm'):
    """A record and a row for a new constant with the dependencies and status of record 0 (whatever they are)."""
    base = recs[0].split(' ')
    d = int(base[3])
    old_text = bytes.fromhex(base[-1]).decode('utf-8')
    status = old_text[old_text.index("' "):]
    name = '.'.join(str(p) for p in parts)
    text = "'" + name + status
    rec = ['D', '0', enc(parts), str(d)] + base[4:4 + d] + [text.encode('utf-8').hex()]
    row = ['I', '0', kind, enc(NS + [module_stem]), enc(parts)]
    return rec, row


# S1 the genuine copy
d = case_dir('S1')
record('S1', 'genuine copy', 'ACCEPT', *run(['check', d, MODS]))

# S2 a public theorem nested under a required target's name (a user-style name, not a generated one)
d = case_dir('S2')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, NS + ['firstContact_later_visits_pos', 'extra_user'], 'VisitCount')
store(d, recs + [rec], rows + [row])
record('S2', 'a consistent extra PUBLIC record named <target>.extra_user (it is not a generated auxiliary)', 'REJECT', *run(['check', d, MODS]))

# S3 the name printed in a record's text differs from the record's identity (transcript consistent with the text)
d = case_dir('S3')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
t = bytes.fromhex(recs[0][-1]).decode('utf-8')
t2 = "'TurmiteLean.Highways.PlateauFirstContactVisitCount.some_other_name" + t[t.index("' "):]
recs[0][-1] = t2.encode('utf-8').hex()
store(d, recs, rows)
record('S3', "record 0's text names another constant than its identity field", 'REJECT', *run(['check', d, MODS]))

# S4 an upper-case hexadecimal digit in a name component
d = case_dir('S4')
p = os.path.join(d, STREAM)
s = open(p, encoding='ascii').read()
i = s.index('/s:5475') + 3      # the component TurmiteLean begins 54 75 ...
s2 = s[:i] + s[i:i + 60].replace('6c', '6C', 1) + s[i + 60:]
assert s2 != s
open(p, 'w', encoding='ascii').write(s2)
record('S4', 'one upper-case hexadecimal digit in a name of the stream', 'REJECT', *run(['check', d, MODS]))

# S5 a CR before the first LF of the transcript
d = case_dir('S5')
p = os.path.join(d, TRANS)
b = open(p, 'rb').read()
open(p, 'wb').write(b.replace(b'\n', b'\r\n', 1))
record('S5', 'CR LF after the first transcript line', 'REJECT', *run(['check', d, MODS]))

# S6 a line after the table's last line
d = case_dir('S6')
open(os.path.join(d, TABLE), 'a', encoding='ascii').write('I %d thm 1/s:58 1/s:58\n' % len(load(d)[1]))
record('S6', "a row appended after the table's `end N`", 'REJECT', *run(['check', d, MODS]))

# S7 a row whose module is a submodule (five components)
d = case_dir('S7')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rows[0][3] = enc(NS + ['VisitCount', 'Sub'])
store(d, recs, rows)
record('S7', "row 0's module is ...PlateauFirstContactVisitCount.VisitCount.Sub", 'REJECT', *run(['check', d, MODS]))

# S8 an empty signatures file
d = case_dir('S8')
open(os.path.join(d, SIGS), 'w').write('')
record('S8', 'the signatures file is empty', 'REJECT', *run(['check', d, MODS]))

# S9 an auxiliary-shaped name under a NON-primary prefix: <namespace>.unknown._proof_1_1
d = case_dir('S9')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, NS + ['unknown', '_proof_1_1'], 'VisitCount')
store(d, recs + [rec], rows + [row])
record('S9', 'an extra record <namespace>.unknown._proof_1_1 (its parent is not an audited declaration)', 'REJECT', *run(['check', d, MODS]))

# S10 a record whose kind is def (admitted by the checker, to be REPORTED)
d = case_dir('S10')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(rows) if r[4] != recs[0][2] and '5f70726f6f66' in r[4])    # an auxiliary (_proof)
rows[k][2] = 'def'
store(d, recs, rows)
code, first = run(['check', d, MODS])
p = subprocess.run(['python3', '-I', CK, 'check', d, MODS], capture_output=True, text=True)
record('S10', 'an auxiliary given the kind def (a generated auxiliary must be a theorem)', 'REJECT', code, first)

# S11 a PRIVATE declaration given the kind def: admitted, and reported
d = case_dir('S11')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(rows) if r[4].startswith('10/s:5f70726976617465'))   # _private, 4 module components, 0, 3 namespace components, one short name
rows[k][2] = 'def'
store(d, recs, rows)
p = subprocess.run(['python3', '-I', CK, 'check', d, MODS], capture_output=True, text=True)
record('S11', 'a private declaration given the kind def: admitted and reported (%s)' % ('line present' if 'Definitions among them: 1' in p.stdout else 'LINE MISSING'), 'ACCEPT', *run(['check', d, MODS]))

# S12 one character of a captured statement changed, blocks intact
d = case_dir('S12')
p = os.path.join(d, SIGS)
s = open(p, encoding='utf-8').read()
assert s.count('u < v') == 8
open(p, 'w', encoding='utf-8').write(s.replace('u < v', 'u ≤ v', 1))
record('S12', 'the FIRST captured statement reads u ≤ v instead of u < v', 'REJECT', *run(['check', d, MODS]))

# S13 an extra record of the generated-auxiliary shape under a target, kind thm (the checker cannot know how many Lean made)
d = case_dir('S13')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, NS + ['firstContact_later_visits_pos', '_proof_1_9'], 'VisitCount')
store(d, recs + [rec], rows + [row])
record('S13', 'an extra theorem record <target>._proof_1_9: the shape of a generated auxiliary (a documented limit of a name test)', 'ACCEPT', *run(['check', d, MODS]))

# S14 a name with a string component that would need escaping (it contains a dot)
d = case_dir('S14')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, NS + ['firstContact_later_visits_pos', '_proof_1.9'], 'VisitCount')
store(d, recs + [rec], rows + [row])
record('S14', 'an extra record whose last component is the single string _proof_1.9', 'REJECT', *run(['check', d, MODS]))

# S15 two further components under a target
d = case_dir('S15')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, NS + ['firstContact_later_visits_pos', '_proof_1_9', '_proof_1_1'], 'VisitCount')
store(d, recs + [rec], rows + [row])
record('S15', 'an extra record <target>._proof_1_9._proof_1_1 (two further components)', 'REJECT', *run(['check', d, MODS]))

# scan cases on scratch copies of VisitCount.lean
src = open(MODS + '/VisitCount.lean', encoding='utf-8').read()
src2 = open(MODS + '/ShortestGap.lean', encoding='utf-8').read()
anchor = '\n#print ' + 'axioms firstContact_later_visits_pos\n'
assert src.count(anchor) == 1
sd = os.path.join(OUT, 'scan')
os.makedirs(sd)


def scan_case(name, inserted, what, want):
    d = os.path.join(sd, name)
    os.makedirs(d)
    p = os.path.join(d, 'VisitCount.lean')
    open(p, 'w', encoding='utf-8').write(src.replace(anchor, '\n' + inserted + anchor))
    record(name, what, want, *run(['scan', '--module', p]))


scan_case('T1', 'theorem extra_public_theorem : True := trivial', 'a ninth PUBLIC theorem declared in the module source', 'REJECT')
scan_case('T2', '@[simp] theorem top_right_extra : True := trivial', 'a theorem carrying an attribute', 'REJECT')
scan_case('T3', 'private theorem extra_private_helper : True := trivial', 'a further private theorem (the surface is unchanged)', 'ACCEPT')
scan_case('T4', 'theorem firstContact_later_visits_pos.user_made : True := trivial', 'a public theorem nested under a target name', 'REJECT')
scan_case('T5', 'open Classical in\ntheorem extra_after_open : True := trivial', 'a public theorem behind `open ... in`', 'REJECT')
scan_case('T6', 'lemma extra_lemma : True := trivial', 'a declaration by the word lemma (not a command of this library: it does not build; no rule asked for)', 'ACCEPT')
scan_case('T7', 'open Classical in theorem extra_same_line : True := trivial', 'a public theorem on one line after `open ... in`', 'REJECT')
scan_case('T8', 'open Classical in def extra_def : Nat := 0', 'a definition on one line after `open ... in`', 'REJECT')
scan_case('T9', 'private theorem extra.dotted : True := trivial', 'a private theorem with a dotted name', 'REJECT')
scan_case('T10', '/-- A remark that contains the word theorem in the middle of a line, and def and instance too. -/\nprivate theorem extra_documented : True := trivial', 'a docstring that mentions theorem, def and instance', 'ACCEPT')
scan_case('T11', 'protected theorem extra_protected : True := trivial', 'a protected theorem', 'REJECT')
scan_case('T12', 'theorem firstContact_later_visits_pos_extra : True := trivial', 'a public theorem whose name only BEGINS with a target name', 'REJECT')
scan_case('T13', 'run_elab pure ()', 'a run_elab command', 'REJECT')
scan_case('T14', 'run_meta pure ()', 'a run_meta command', 'REJECT')
scan_case('T15', 'builtin_initialize pure ()', 'a builtin_initialize command', 'REJECT')
scan_case('T16', '#compile extra', 'a #compile command', 'REJECT')
scan_case('T17', '-- a remark that mentions run_meta', 'the word run_meta in a comment (token tests include comments)', 'REJECT')


# ===================== cases carried over from the round before the previous one =====================
TARGET = NS + ['firstContact_later_visits_pos']

# N1 the captured signature with the proof term elided (what Lean prints WITHOUT pp.proofs)
d = case_dir('N1')
p = os.path.join(d, SIGS)
s = open(p, encoding='utf-8').read()
import re
s2, k = re.subn(r'\((?:\S*\.)?BlockAligned\.finiteRotorSupport (?:\S*\.)?blank_blockAligned\)', '⋯', s)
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
rec, row = new_record([' '.join(r) for r in recs], rows, NS + ['Inner', 'firstContact_later_visits_pos'], 'VisitCount')
store(d, recs + [rec], rows + [row])
record('N5', 'a consistent extra public record <namespace>.Inner.firstContact_later_visits_pos', 'REJECT', *run(['check', d, MODS]))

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
aux =[i for i, r in enumerate(recs) if r[2].split('/')[1:len(TARGET) + 1] == enc(TARGET).split('/')[1:] and i != k]
keep = [i for i in range(len(recs)) if i != k and i not in aux]
store(d, [recs[i] for i in keep], [rows[i] for i in keep])
record('N7', 'the target and its %d generated auxiliaries removed consistently (the signature file untouched)' % len(aux), 'REJECT', *run(['check', d, MODS]))

# further scan cases on scratch copies of VisitCount.lean
scan_case('U1', 'set_option maxHeartbeats 400000 in\nprivate theorem extra_hb : True := trivial', 'a set_option before a private theorem', 'REJECT')
scan_case('U2', 'abbrev TopRightExtra : Nat := 0', 'an abbreviation declared in the module', 'REJECT')
scan_case('U3', 'noncomputable def extra_nc : Nat := 0', 'a noncomputable definition', 'REJECT')
scan_case('U4', 'attribute [simp] firstContact_later_visits_pos', 'an attribute command naming the target', 'REJECT')
scan_case('U5', 'private theorem extra_decide : (2 : Nat) + 2 = 4 := by decide', 'a private theorem closed by decide (kernel-checked; the surface is unchanged)', 'ACCEPT')
scan_case('U6', 'private theorem extra_nd : (2 : Nat) + 2 = 4 := by native_decide', 'a private theorem closed by native_decide', 'REJECT')
scan_case('U7', '#reduce (2 : Nat) + 2', 'a #reduce command', 'REJECT')
scan_case('U8', '#eval (2 : Nat) + 2', 'an #eval command', 'REJECT')
scan_case('U9', "theorem firstContact_later_visits_pos' : True := trivial", "a further public theorem whose name is the target's with a prime", 'REJECT')
scan_case('U10', 'namespace Inner\ntheorem firstContact_later_visits_pos : True := trivial\nend Inner',
          'a public theorem of the target\'s short name inside a nested namespace (the kernel name differs; see N5 for the kernel-level check)', 'REJECT')

# U11 the published theorem renamed throughout the source copy
dd = os.path.join(sd, 'U11')
os.makedirs(dd)
pp = os.path.join(dd, 'VisitCount.lean')
assert src.count('firstContact_later_visits_pos') >= 2
open(pp, 'w', encoding='utf-8').write(src.replace('firstContact_later_visits_pos', 'firstContact_later_visits_posX'))
record('U11', 'the public theorem renamed throughout the module source (a public name that is not the target)', 'REJECT', *run(['scan', '--module', pp]))

# V1, V2 the driver role of the scan
DRV = REPO + 'scripts/plateau_first_contact_visit_count/'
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
    assert s.count('u < v') == 8
    open(p, 'w', encoding='utf-8').write(s.replace('u < v', 'u ≤ v', 1))
pr = subprocess.run(['python3', '-I', os.path.join(ck_dir, 'check_outputs.py'), 'check', d, MODS], capture_output=True, text=True)
record('L1', 'LIMIT: a scratch copy of the checker beside an expected file changed in the same way as the captured signature', 'ACCEPT',
       pr.returncode, (pr.stderr.strip() or pr.stdout.strip()).split('\n')[0])

# ===================== cases carried over from the previous round: the SIXTH target and the pair =====================
TARGET2 = NS + ['topRight_cell_shares_iff_onGamma_succ']


def split_blocks(s):
    """The captured signatures as (block of the first target, block of the second): the second block begins at the
    line that first names the second target."""
    i = s.index('topRight_cell_shares_iff_onGamma_succ')
    start = s.rfind('\n', 0, i) + 1
    b1, b2 = s[:start], s[start:]
    assert 'firstContact_later_visits_pos' in b1 and 'firstContact_later_visits_pos' not in b2
    assert b1.endswith('\n') and b2.endswith('\n')
    return b1, b2


# X1 the second target's record and row removed consistently, the signature file untouched
d = case_dir('X1')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(recs) if r[2] == enc(TARGET2))
keep = [i for i in range(len(recs)) if i != k]
store(d, [recs[i] for i in keep], [rows[i] for i in keep])
record('X1', 'the SIXTH target removed consistently from stream, table and transcript (the signature file untouched)', 'REJECT', *run(['check', d, MODS]))

# X2 the second target's signature block removed from the signatures file
d = case_dir('X2')
p = os.path.join(d, SIGS)
b1, b2 = split_blocks(open(p, encoding='utf-8').read())
open(p, 'w', encoding='utf-8').write(b1)
record('X2', "the signatures file holds the five blocks of the module VisitCount only", 'REJECT', *run(['check', d, MODS]))

# X3 the two signature blocks in the other order
d = case_dir('X3')
p = os.path.join(d, SIGS)
b1, b2 = split_blocks(open(p, encoding='utf-8').read())
open(p, 'w', encoding='utf-8').write(b2 + b1)
record('X3', 'the three blocks of the module ShortestGap before the five of the module VisitCount', 'REJECT', *run(['check', d, MODS]))

# X4 the second target's row given the kind def
d = case_dir('X4')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(rows) if r[4] == enc(TARGET2))
rows[k][2] = 'def'
store(d, recs, rows)
record('X4', 'the SIXTH public target given the kind def', 'REJECT', *run(['check', d, MODS]))

# X5 one character of the SIXTH captured statement changed (the existential made universal)
d = case_dir('X5')
p = os.path.join(d, SIGS)
b1, b2 = split_blocks(open(p, encoding='utf-8').read())
assert b2.count('∃ y b') == 2
open(p, 'w', encoding='utf-8').write(b1 + b2.replace('∃ y b', '∀ y b', 1))
record('X5', 'the SIXTH captured statement reads ∀ y b instead of ∃ y b', 'REJECT', *run(['check', d, MODS]))

# X6 the first block twice (the second target's statement replaced by a copy of the first)
d = case_dir('X6')
p = os.path.join(d, SIGS)
b1, b2 = split_blocks(open(p, encoding='utf-8').read())
open(p, 'w', encoding='utf-8').write(b1 + b1)
record('X6', "the five blocks of the module VisitCount twice, the three of the module ShortestGap absent", 'REJECT', *run(['check', d, MODS]))

# X7 a consistent extra PUBLIC record nested under the SIXTH target with a user-style name
d = case_dir('X7')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, TARGET2 + ['extra_user'], 'ShortestGap')
store(d, recs + [rec], rows + [row])
record('X7', 'a consistent extra PUBLIC record named <sixth target>.extra_user', 'REJECT', *run(['check', d, MODS]))

# X8, X9 scan cases for the second target
scan_case('X8', 'theorem topRight_cell_shares_iff_onGamma_succ.user_made : True := trivial', 'a public theorem nested under the SIXTH target name', 'REJECT')
dd = os.path.join(sd, 'X9')
os.makedirs(dd)
pp = os.path.join(dd, 'ShortestGap.lean')
assert src2.count('topRight_cell_shares_iff_onGamma_succ') >= 2
open(pp, 'w', encoding='utf-8').write(src2.replace('topRight_cell_shares_iff_onGamma_succ', 'topRight_cell_shares_iff_onGamma_succX'))
record('X9', 'the SIXTH public theorem renamed throughout the module source (a public name that is not a target)', 'REJECT', *run(['scan', '--module', pp]))


# ===================== cases NEW in this round: the TWO defining modules (written before I saw the driver) =====================
MOD_A, MOD_B = enc(NS + ['VisitCount']), enc(NS + ['ShortestGap'])
PRIV = '10/s:5f70726976617465'      # _private, four module components, 0, three namespace components, one short name


def modules_dir(name, names, extra=None):
    """A scratch directory holding copies of the named module files (and, if given, one extra file)."""
    m = os.path.join(OUT, name + '_modules')
    os.makedirs(m)
    for n in names:
        shutil.copyfile(os.path.join(MODS, n), os.path.join(m, n))
    if extra:
        open(os.path.join(m, extra), 'w', encoding='utf-8').write('-- an extra file\n')
    return m


# Y1 the FIRST public target's row attributed to the OTHER new module (a public name does not encode its module)
d = case_dir('Y1')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(rows) if r[4] == enc(TARGET))
assert rows[k][3] == MOD_A
rows[k][3] = MOD_B
store(d, recs, rows)
record('Y1', "the FIRST public target's row gives the module ShortestGap (the table would misstate its defining module)", 'REJECT', *run(['check', d, MODS]))

# Y2 a PRIVATE declaration of VisitCount attributed to ShortestGap (its private name encodes VisitCount)
d = case_dir('Y2')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
k = next(i for i, r in enumerate(rows) if r[4].startswith(PRIV) and r[3] == MOD_A)
rows[k][3] = MOD_B
store(d, recs, rows)
record('Y2', "a private declaration of VisitCount whose row gives the module ShortestGap", 'REJECT', *run(['check', d, MODS]))

# Y3 the module source directory holds only ONE of the two module files
d = case_dir('Y3')
record('Y3', 'the module source directory holds VisitCount.lean only (rows name a module without a file there)', 'REJECT',
       *run(['check', d, modules_dir('Y3', ['VisitCount.lean'])]))

# Y4 the module source directory holds a third file
d = case_dir('Y4')
record('Y4', 'the module source directory holds a third file Extra.lean (a module file without a row)', 'REJECT',
       *run(['check', d, modules_dir('Y4', ['VisitCount.lean', 'ShortestGap.lean'], 'Extra.lean')]))

# Y5 every record of the module ShortestGap removed consistently (the signature file untouched)
d = case_dir('Y5')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
keep = [i for i, r in enumerate(rows) if r[3] != MOD_B]
assert 0 < len(keep) < len(rows)
store(d, [recs[i] for i in keep], [rows[i] for i in keep])
record('Y5', 'all %d records of the module ShortestGap removed consistently' % (len(rows) - len(keep)), 'REJECT', *run(['check', d, MODS]))

# Y6 every record of ShortestGap removed AND the module directory reduced to VisitCount.lean (a one-module audit
# presented as the whole): the second target is then missing
d = case_dir('Y6')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
keep = [i for i, r in enumerate(rows) if r[3] != MOD_B]
store(d, [recs[i] for i in keep], [rows[i] for i in keep])
record('Y6', 'the records of ShortestGap removed and the module directory reduced to VisitCount.lean', 'REJECT',
       *run(['check', d, modules_dir('Y6', ['VisitCount.lean'])]))

# Y7 the scan on the two genuine modules together
record('Y7', 'the two genuine modules, in the module role', 'ACCEPT',
       *run(['scan', '--module', MODS + '/VisitCount.lean', '--module', MODS + '/ShortestGap.lean']))

# Y8 a public theorem with the FIRST target's short name added to a copy of the OTHER module (two modules of one
# namespace cannot both declare it: Lean refuses the second declaration when it builds the importing module; the
# question here is what the lexical scan does)
dd = os.path.join(sd, 'Y8')
os.makedirs(dd)
pp = os.path.join(dd, 'ShortestGap.lean')
anchor2 = '\n#print ' + 'axioms topRight_cell_shares_iff_onGamma_succ\n'
assert src2.count(anchor2) == 1
open(pp, 'w', encoding='utf-8').write(src2.replace(anchor2, '\ntheorem firstContact_later_visits_pos : True := trivial' + anchor2))
record('Y8', "a copy of ShortestGap.lean that also declares a public theorem with the FIRST target's short name", 'REJECT',
       *run(['scan', '--module', MODS + '/VisitCount.lean', '--module', pp]))

# Y9 a consistent extra private record whose private name and row name a module that has no file in the directory
d = case_dir('Y9')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, ['_private'] + NS + ['Other', 0] + NS + ['extra_private'], 'Other')
store(d, recs + [rec], rows + [row])
record('Y9', 'a consistent extra private record of a module Other that has no file in the module directory', 'REJECT', *run(['check', d, MODS]))


bad = [r for r in results if not r[3]]
print('\n%s: %d cases | as wanted: %d | NOT as wanted: %d %s' % (LABEL, len(results), len(results) - len(bad), len(bad), [r[0] for r in bad]))
