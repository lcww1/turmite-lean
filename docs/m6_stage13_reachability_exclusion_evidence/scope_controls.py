"""Negative controls of the scope scan (brief step 5(a)). Writes mutated TEXT copies of the three modules (names ending in
.txt, never compiled) into <out dir> (a new directory, pruned from the scan's scratch-file walk), runs scope_scan.py
with each copy in place of its module, and records each exit status; every one must be 1 (the scan rejects it).
Reads the three modules (printed); writes only into <out dir> and the summary file. After the layout of the previous
Lean milestone's scope_controls.py (a read-only model). Each copy plants ONE violation:
 n01 module 1, a comment `-- blank`;  n02 module 1, a term `lapIter 5 σ₀`;  n03 module 2, a helper stated with
 `lapIter 11 blank`;  n04 module 2, `decide` as the last step of [S5];  n05 module 3, [S21] proved by `decide`;
 n06 module 2, an `#eval` line;  n07 module 2, a helper proved by `rfl`;  n08 module 1, a comment naming blankCore;
 n09 module 2, a comment naming visitedIter_nine_ne_thirteen_blank;  n10 module 2, `simp only [Int.zero_add]` in a
 helper;  n11 module 2, `omega` as the last step of [S13];  n12 module 2, the fixed text of [S13] with `s % 4 = 3`;
 n13 module 2, an import of module 3;  n14 module 1, an `unfold lapIter` step.
Usage: python3 -I scope_controls.py <scope_scan.py> <statements> <controls.md> <module1> <module2> <module3>
<scratch dir> <out dir> <summary file>"""
import os, subprocess, sys
scan, st, ctl, m1, m2, m3, A, od, summ = sys.argv[1:10]
OPENED = []
def rd(p):
    OPENED.append(p)
    return open(p, encoding='utf-8').read()
os.makedirs(od, exist_ok=False)
t1, t2, t3 = rd(m1), rd(m2), rd(m3)
def once(t, a, b):
    assert t.count(a) == 1, a
    return t.replace(a, b)
END = '\nend TurmiteLean.Parity\n'
S13_TAIL = '→ visitedIter s blank emptyVisited = visitedIter 13 blank emptyVisited → s % 4 = 1 := by'
copies = [
    ('n01_module1_blank_in_comment.txt', 1, once(t1, 'open Classical\n', 'open Classical\n-- blank\n')),
    ('n02_module1_lapIter_literal.txt', 1, once(t1, '  rewrite [W_returnTime_symbols σ₀ hb i] at hpar\n',
                                               '  rewrite [W_returnTime_symbols σ₀ hb i] at hpar\n  have _h5 := lapIter 5 σ₀\n')),
    ('n03_module2_lapIter11.txt', 2, once(t2, END, '\ntheorem n03_helper : lapIter 11 blank = lapIter 11 blank := Eq.refl _\n' + END)),
    ('n04_module2_decide_in_S5.txt', 2, once(t2, '  exact stage13Change_support_odd x s hs\n', '  decide\n')),
    ('n05_module3_decide_in_S21.txt', 3, once(t3, ':=\n  fun h => Bool.false_ne_true\n', ':= by\n  decide\n  fun h => Bool.false_ne_true\n')),
    ('n06_module2_eval.txt', 2, once(t2, END, '\n#eval (1 : Nat)\n' + END)),
    ('n07_module2_rfl_helper.txt', 2, once(t2, END, '\ntheorem n07_helper : (1 : Nat) = 1 := rfl\n' + END)),
    ('n08_module1_names_blankCore.txt', 1, once(t1, 'open Classical\n', 'open Classical\n-- see blankCore\n')),
    ('n09_module2_names_O1.txt', 2, once(t2, 'open Classical\n', 'open Classical\n-- visitedIter_nine_ne_thirteen_blank\n')),
    ('n10_module2_simp.txt', 2, once(t2, '  (congrArg (fun y : Int => V ((0 : Int), y)) (Int.zero_add (L : Int))).symm.trans h\n',
                                     '  by simp only [Int.zero_add] at h; exact h\n')),
    ('n11_module2_omega_in_S13.txt', 2, once(t2, '  exact nat_mod_four_eq_one_of_flux _ _ _ s hflux13 hfluxs hdiff hC\n', '  omega\n')),
    ('n12_module2_S13_text.txt', 2, once(t2, S13_TAIL, S13_TAIL.replace('s % 4 = 1 :=', 's % 4 = 3 :='))),
    ('n13_module2_imports_module3.txt', 2, once(t2, 'import TurmiteLean.Parity.ReturnChronology\n',
                                               'import TurmiteLean.Parity.ReturnChronology\nimport TurmiteLean.Parity.Stage13ReachabilityExclusion\n')),
    ('n14_module1_unfold.txt', 1, once(t1, '  intro σ₀ hb i τ hrot hodd j hij heq\n', '  intro σ₀ hb i τ hrot hodd j hij heq\n  unfold lapIter\n')),
]
lines = ['Negative controls of the scope scan (scope_controls.py, python3 -I): %d mutated TEXT copies (.txt, never' % len(copies),
         'compiled), each passed to scope_scan.py in place of its module; each must make the scan exit 1.', '']
bad = 0
for name, which, text in copies:
    p = os.path.join(od, name)
    open(p, 'w', encoding='utf-8').write(text)
    mods = [m1, m2, m3]
    mods[which - 1] = p
    argv = ['python3', '-I', scan, st, ctl] + mods + [A]
    r = subprocess.run(argv, capture_output=True)
    out = r.stdout.decode('utf-8')
    open(p[:-4] + '_scan_output.txt', 'w', encoding='utf-8').write(out + r.stderr.decode('utf-8'))
    fails = [l.strip() for l in out.split('\n') if l.strip().startswith('FAIL')]
    ok = r.returncode == 1
    bad += not ok
    lines.append('%s (in place of module %d): scan exit %d (%s); scan FAIL lines: %s' %
                 (name, which, r.returncode, 'rejected, as required' if ok else 'NOT REJECTED', fails))
lines.append('')
lines.append('controls rejected: %d of %d' % (len(copies) - bad, len(copies)))
lines.append('files opened by this driver: ' + ', '.join(OPENED))
open(summ, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
sys.exit(0 if bad == 0 else 1)
