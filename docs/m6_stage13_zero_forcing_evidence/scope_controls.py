"""Negative controls of the scope scan (brief step 5(b)). Writes six mutated TEXT copies of the two modules (names
ending in .txt, never compiled) into <out dir>, runs scope_scan.py with each copy in place of its module, and records
each exit status; every one must be 1 (the scan rejects it). Reads the two modules (printed); writes only into <out dir>
and the summary file. The copies: (n1) module 1 with the word `blank` in a comment; (n2) module 2 with `lapIter 14 blank`
in the statement of [S1]; (n3) module 2 naming `lapIter_thirteen_blank` (as the proof of [S1]); (n4) module 2 with an
added helper theorem; (n5) module 2 with an `#eval` line (of a closed numeral); (n6) module 1 with a bare `by decide`
whose goal is not shown. Usage: python3 -I scope_controls.py <scope_scan.py> <statements> <controls.md> <module1>
<module2> <scratch dir> <out dir> <summary file>"""
import os, subprocess, sys
scan, st, ctl, m1, m2, A, od, summ = sys.argv[1:9]
OPENED = []
def rd(p):
    OPENED.append(p)
    return open(p, encoding='utf-8').read()
os.makedirs(od, exist_ok=False)
t1, t2 = rd(m1), rd(m2)
def once(t, a, b):
    assert t.count(a) == 1, a
    return t.replace(a, b)
S1 = 'theorem stage13_field_reflInvariant : ReflInvariant (lapIter 13 blank) :='
copies = [
    ('n1_module1_blank_in_comment.txt', 1, once(t1, 'open Classical\n', 'open Classical\n-- blank\n')),
    ('n2_module2_lapIter14.txt', 2, once(t2, S1, S1.replace('lapIter 13 blank', 'lapIter 14 blank'))),
    ('n3_module2_names_table_theorem.txt', 2, once(t2, '  lapIter_reflect 13 blank blank_reflInvariant\n',
                                                  '  lapIter_thirteen_blank\n')),
    ('n4_module2_helper_theorem.txt', 2, once(t2, '\nend TurmiteLean.Parity\n',
                                             '\ntheorem stage13_helper : True := trivial\n\nend TurmiteLean.Parity\n')),
    ('n5_module2_eval.txt', 2, once(t2, '\nend TurmiteLean.Parity\n', '\n#eval (1 : Nat)\n\nend TurmiteLean.Parity\n')),
    ('n6_module1_bare_decide.txt', 1, once(t1, '(by decide : (1 : Parity) ≠ 0)', '(by decide)')),
]
lines = ['Negative controls of the scope scan (scope_controls.py, python3 -I): six mutated TEXT copies (.txt, never',
         'compiled), each passed to scope_scan.py in place of its module; each must make the scan exit 1.', '']
bad = 0
for name, which, text in copies:
    p = os.path.join(od, name)
    open(p, 'w', encoding='utf-8').write(text)
    argv = ['python3', '-I', scan, st, ctl, p if which == 1 else m1, p if which == 2 else m2, A]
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
