#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): read the subagent's table of control results (one line per
invocation, five fields separated by ' | ': control | exit status | first line on standard error | first line on
standard output | command; the first line is the heading) and compare each row with the outcome that the session
fixed for it (exit status, and the rule that begins the diagnostic), listed in REQUIRED below. A control that the
subagent added has no entry there: it is listed as added, with its outcome. Text only; reads one file, writes nothing.
usage: python3 -I controls_table_lvs.py <results.txt>"""
import collections, hashlib, re, sys
T = ('topRight_cell_north_history_eq_natParity_last_pass', 'topRight_cell_last_pass_exchanged',
     'topRight_cell_side_history_eq_natParity_last_pass', 'not_both_entry_sides_support_of_gap_three')
# (exit status, the rule that must begin the diagnostic or 'pass'); None for the exit = reported either way
REQUIRED = {'C1': (0, 'pass'), 'C2': (1, 'W5'), 'C3': (1, 'W3'), 'C5': (1, 'W9'), 'C6': (1, 'W9'), 'C7': (1, 'W8'),
            'C8': (1, 'W9'), 'C9': (1, 'W7'), 'C10e': (1, 'W10'), 'C10f': (1, 'W10'), 'C11e': (1, 'W11'),
            'C12a': (1, 'W8'), 'C12b': (1, 'W8'), 'C12c': (1, 'W8'), 'C13': (0, 'pass'),
            'C14g_docstring_line_instance': (0, 'pass'), 'C15_same_destination': (2, 'refused (exists)'),
            'C16_nested_destination': (2, 'refused (marker)'), 'C18_other_target_name_in_LastVisit': (None, None)}
for x in 'abcd':
    REQUIRED['C4' + x] = (1, 'W4'); REQUIRED['C10' + x] = (1, 'W10'); REQUIRED['C11' + x] = (1, 'W11')
for n in ('C14a_comment_bare_word', 'C14b_native_decide_line', 'C14c_set_option_line', 'C14d_def_line',
          'C14e_fifth_public_theorem', 'C14f_attribute_line', 'C14h_fifth_public_theorem_in_SupportArcs'):
    REQUIRED[n] = (1, 'scan')
for t in T:
    REQUIRED['C17scan_' + t] = (None, None); REQUIRED['C17sig_' + t] = (1, 'W10'); REQUIRED['C17inv_' + t] = (1, 'W4')
b = open(sys.argv[1], 'rb').read()
print('results file: %d bytes, sha256 %s' % (len(b), hashlib.sha256(b).hexdigest()))
lines = [l for l in b.decode('utf-8').split('\n') if l.strip()]
assert lines[0].startswith('control | exit status | '), lines[0][:60]
rows = []
for l in lines[1:]:
    f = l.split(' | ')
    assert len(f) == 5, (len(f), l[:80])
    name, ex, err, out, cmd = f
    kind = 'check' if 'check_outputs.py check' in cmd else 'scan' if 'check_outputs.py scan' in cmd else 'shell' if 'verify_plateau_last_visit_support_arcs.sh' in cmd else 'other'
    diag = err or out
    m = re.match(r'^(W\d+):|^(scan):|^verify_plateau_last_visit_support_arcs: (refused \(\w+\))', diag)
    rule = next(g for g in m.groups() if g) if m else ('pass' if ' passed for ' in diag else 'other')
    rows.append((name, int(ex), rule, kind, diag))
names = [r[0] for r in rows]
print('rows: %d | distinct control names: %d | by program: %s' % (len(rows), len(set(names)), dict(sorted(collections.Counter(r[3] for r in rows).items()))))
print('by exit status: %s' % dict(sorted(collections.Counter(r[1] for r in rows).items())))
print('fixed outcomes in my table: %d | of them present in the file: %d | missing from the file: %s' % (len(REQUIRED), sum(1 for n in REQUIRED if n in names), sorted(n for n in REQUIRED if n not in names)))
ok = look = rep = 0
for name, ex, rule, kind, diag in rows:
    if name not in REQUIRED: continue
    rex, rrule = REQUIRED[name]
    if rex is None:
        rep += 1; print('   reported either way: %-58s exit %d | %s | %s' % (name, ex, rule, diag[:90]))
    elif ex == rex and rule == rrule: ok += 1
    else:
        look += 1; print('   LOOK: %s exit %d rule %s | required exit %d rule %s | %s' % (name, ex, rule, rex, rrule, diag[:120]))
print('rows with the fixed exit status and rule: %d | rows not as fixed: %d | rows reported either way: %d' % (ok, look, rep))
added = [r for r in rows if r[0] not in REQUIRED]
print('controls added by the subagent (no fixed outcome of mine): %d' % len(added))
for name, ex, rule, kind, diag in added:
    print('   %-36s %-5s exit %d | %s | %s' % (name, kind, ex, rule, diag[:130]))
print('rules met at least once among the rejected rows: %s' % sorted(set(r[2] for r in rows if r[1] != 0), key=lambda s: (len(s), s)))
