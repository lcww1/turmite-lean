#!/usr/bin/env python3
"""Orchestrator (plateau mask arcs and slide failure): my own sample of the focused driver's checker, THIRD VERSION (the second with five further scan cases for the tokens of the third round)
(written while the subagent was tightening the checker, before I saw the result: the cases of the first version
with what the tightened rules should do, and further cases for the new rules)
(scripts/plateau_slide_failure/check_outputs.py), independent of the subagent's controls. Each case copies the five
outputs of a genuine run into its own scratch directory, changes them, and runs the checker (`python3 -I`), the only
process this script starts. The scan cases use scratch copies of MaskArcs.lean. Nothing in the repository is written.
Each case states what a checker that establishes the driver's claims should do (REJECT or ACCEPT) and what this one did.
usage: python3 -I my_checker_sample.py <genuine output dir> <new scratch dir> <label>"""
import os, shutil, subprocess, sys

REPO = '/Users/liamwelsh/Claude/turmite-lean/'
CK = REPO + 'scripts/plateau_slide_failure/check_outputs.py'
MODS = REPO + 'TurmiteLean/Highways/PlateauSlideFailure'
GEN, OUT, LABEL = sys.argv[1], sys.argv[2], sys.argv[3]
assert os.path.isdir(GEN) and not os.path.exists(OUT)
os.makedirs(OUT)
STREAM, TRANS, TABLE, SIGS = ('plateau_slide_failure_kernel_identities.txt', 'plateau_slide_failure_kernel_axiom_audit.txt',
                              'plateau_slide_failure_kernel_declarations.txt', 'plateau_slide_failure_theorem_statements.txt')
NS = ['TurmiteLean', 'Highways', 'PlateauSlideFailure']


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
        f.write('\n'.join(['turmite-lean-kernel-identities 1 plateau_slide_failure %d' % len(recs)] + [' '.join(r) for r in recs]
                          + ['end %d %d %d' % (len(recs), dep_total, sum(len(x) for x in texts))]) + '\n')
    with open(os.path.join(d, TABLE), 'w', encoding='ascii') as f:
        f.write('\n'.join(['turmite-lean-kernel-declarations 1 plateau_slide_failure %d' % len(rows)] + [' '.join(r) for r in rows]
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
rec, row = new_record([' '.join(r) for r in recs], rows, NS + ['two_step_slide_fails_iff', 'extra_user'], 'SlideFailure')
store(d, recs + [rec], rows + [row])
record('S2', 'a consistent extra PUBLIC record named <target>.extra_user (it is not a generated auxiliary)', 'REJECT', *run(['check', d, MODS]))

# S3 the name printed in a record's text differs from the record's identity (transcript consistent with the text)
d = case_dir('S3')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
t = bytes.fromhex(recs[0][-1]).decode('utf-8')
t2 = "'TurmiteLean.Highways.PlateauSlideFailure.some_other_name" + t[t.index("' "):]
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
open(os.path.join(d, TABLE), 'a', encoding='ascii').write('I 18 thm 1/s:58 1/s:58\n')
record('S6', "a row appended after the table's `end N`", 'REJECT', *run(['check', d, MODS]))

# S7 a row whose module is a submodule (five components)
d = case_dir('S7')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rows[0][3] = enc(NS + ['MaskArcs', 'Sub'])
store(d, recs, rows)
record('S7', "row 0's module is ...PlateauSlideFailure.MaskArcs.Sub", 'REJECT', *run(['check', d, MODS]))

# S8 an empty signatures file
d = case_dir('S8')
open(os.path.join(d, SIGS), 'w').write('')
record('S8', 'the signatures file is empty', 'REJECT', *run(['check', d, MODS]))

# S9 an auxiliary-shaped name under a NON-primary prefix: <namespace>.unknown._proof_1_1
d = case_dir('S9')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, NS + ['unknown', '_proof_1_1'], 'SlideFailure')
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
assert s.count('k < ρ') == 1
open(p, 'w', encoding='utf-8').write(s.replace('k < ρ', 'k ≤ ρ'))
record('S12', 'the captured F2 statement reads k ≤ ρ instead of k < ρ', 'REJECT', *run(['check', d, MODS]))

# S13 an extra record of the generated-auxiliary shape under a target, kind thm (the checker cannot know how many Lean made)
d = case_dir('S13')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, NS + ['two_step_slide_fails_iff', '_proof_1_9'], 'SlideFailure')
store(d, recs + [rec], rows + [row])
record('S13', 'an extra theorem record <target>._proof_1_9: the shape of a generated auxiliary (a documented limit of a name test)', 'ACCEPT', *run(['check', d, MODS]))

# S14 a name with a string component that would need escaping (it contains a dot)
d = case_dir('S14')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, NS + ['two_step_slide_fails_iff', '_proof_1.9'], 'SlideFailure')
store(d, recs + [rec], rows + [row])
record('S14', 'an extra record whose last component is the single string _proof_1.9', 'REJECT', *run(['check', d, MODS]))

# S15 two further components under a target
d = case_dir('S15')
recs, rows = load(d)
recs, rows = [r.split(' ') for r in recs], [r.split(' ') for r in rows]
rec, row = new_record([' '.join(r) for r in recs], rows, NS + ['two_step_slide_fails_iff', '_proof_1_9', '_proof_1_1'], 'SlideFailure')
store(d, recs + [rec], rows + [row])
record('S15', 'an extra record <target>._proof_1_9._proof_1_1 (two further components)', 'REJECT', *run(['check', d, MODS]))

# scan cases on scratch copies of MaskArcs.lean
src = open(MODS + '/MaskArcs.lean', encoding='utf-8').read()
anchor = '\n#print ' + 'axioms returnMask_arcs_before_firstSinglePass\n'
assert src.count(anchor) == 1
sd = os.path.join(OUT, 'scan')
os.makedirs(sd)


def scan_case(name, inserted, what, want):
    d = os.path.join(sd, name)
    os.makedirs(d)
    p = os.path.join(d, 'MaskArcs.lean')
    open(p, 'w', encoding='utf-8').write(src.replace(anchor, '\n' + inserted + anchor))
    record(name, what, want, *run(['scan', '--module', p]))


scan_case('T1', 'theorem extra_public_theorem : True := trivial', 'a fourth PUBLIC theorem declared in the module source', 'REJECT')
scan_case('T2', '@[simp] theorem two_step_extra : True := trivial', 'a theorem carrying an attribute', 'REJECT')
scan_case('T3', 'private theorem extra_private_helper : True := trivial', 'a further private theorem (the surface is unchanged)', 'ACCEPT')
scan_case('T4', 'theorem returnMask_arcs_before_firstSinglePass.user_made : True := trivial', 'a public theorem nested under a target name', 'REJECT')
scan_case('T5', 'open Classical in\ntheorem extra_after_open : True := trivial', 'a public theorem behind `open ... in`', 'REJECT')
scan_case('T6', 'lemma extra_lemma : True := trivial', 'a declaration by the word lemma (not a command of this library: it does not build; no rule asked for)', 'ACCEPT')
scan_case('T7', 'open Classical in theorem extra_same_line : True := trivial', 'a public theorem on one line after `open ... in`', 'REJECT')
scan_case('T8', 'open Classical in def extra_def : Nat := 0', 'a definition on one line after `open ... in`', 'REJECT')
scan_case('T9', 'private theorem extra.dotted : True := trivial', 'a private theorem with a dotted name', 'REJECT')
scan_case('T10', '/-- A remark that contains the word theorem in the middle of a line, and def and instance too. -/\nprivate theorem extra_documented : True := trivial', 'a docstring that mentions theorem, def and instance', 'ACCEPT')
scan_case('T11', 'protected theorem extra_protected : True := trivial', 'a protected theorem', 'REJECT')
scan_case('T12', 'theorem two_step_slide_fails_iff_of_lt_extra : True := trivial', 'a public theorem whose name only BEGINS with a target name', 'REJECT')
scan_case('T13', 'run_elab pure ()', 'a run_elab command', 'REJECT')
scan_case('T14', 'run_meta pure ()', 'a run_meta command', 'REJECT')
scan_case('T15', 'builtin_initialize pure ()', 'a builtin_initialize command', 'REJECT')
scan_case('T16', '#compile extra', 'a #compile command', 'REJECT')
scan_case('T17', '-- a remark that mentions run_meta', 'the word run_meta in a comment (token tests include comments)', 'REJECT')

bad = [r for r in results if not r[3]]
print('\n%s: %d cases | as wanted: %d | NOT as wanted: %d %s' % (LABEL, len(results), len(results) - len(bad), len(bad), [r[0] for r in bad]))
