"""make_check_final.py -- Phase 5 step 3: makes A/check_last_map_final.py from A/check_last_map_p4b.py (Phase 3's
checker with the report-file check of Phase 4) by exact replacements, each of which must occur exactly once. The
changes: the docstring's first lines and usage line; the names of the map, the pending list and the output; two added
checks against IN5/session_tree_list.txt (no destination of the map is a path of the session's staging list; no file
named in the pending list is one either). Writes A/check_last_map_final.py with mode 'x'. ASCII.
Usage: python3 -I make_check_final.py"""
import os

A = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
src = open(os.path.join(A, 'check_last_map_p4b.py'), encoding='utf-8').read()
NL = chr(10)
OLD_DOC = ('"""check_last_map_p4b.py -- Phase 4 step 2: check_last_map.py of Phase 3 with exactly these changes (applied by' + NL +
           'make_check_p4b.py): it checks A/last_map_p4.tsv and A/last_map_p4_pending.txt (made by make_last_map_p4.py), adds' + NL +
           'one check (the report file is mapped exactly once) and no longer calls the report file pending. Writes' + NL +
           "A/last_map_p4b_check_output.txt (mode 'x') and prints a summary. Reads the map, the pending list" + NL)
NEW_DOC = ('"""check_last_map_final.py -- Phase 5 step 3: check_last_map_p4b.py (Phase 3\'s checker with the report-file check)' + NL +
           'with exactly these changes (applied by make_check_final.py): it checks A/last_map.tsv and' + NL +
           'A/last_map_pending_final.txt (made by make_last_map_final.py), and adds two checks against' + NL +
           "IN5/session_tree_list.txt: no destination of the map, and no file named in the pending list, is a path of the" + NL +
           "session's staging list. Writes A/last_map_final_check_output.txt (mode 'x') and prints a summary. Reads the map," + NL +
           'the pending list' + NL)
OLD_PEND = "pending = [l for l in open(os.path.join(A, 'last_map_p4_pending.txt'), encoding='utf-8').read().split(chr(10))[1:] if l]"
NEW_PEND = NL.join([
    "theirs = [l.split('  <-  ')[0] for l in open(os.path.join(SP, 'iif_inputs_phase5', 'session_tree_list.txt'),",
    "                                              encoding='utf-8').read().split(chr(10)) if l and not l.startswith('#')]",
    "shared = sorted(set(dests) & set(theirs))",
    "check(not shared, f'no destination of this map is a path of the session\\'s staging list ({len(theirs)} paths; shared: {shared[:5]})')",
    "pending = [l for l in open(os.path.join(A, 'last_map_pending_final.txt'), encoding='utf-8').read().split(chr(10))[1:] if l]",
    "named = []",
    "for l in pending:",
    "    head = l.split('  -- ')[0]",
    "    toks = __import__('re').findall(r'[\\w./-]+\\.(?:txt|py|tsv)', head)",
    "    base = os.path.dirname(toks[0]) if toks and '/' in toks[0] else ''",
    "    named += [t if '/' in t else base + '/' + t for t in toks]",
    "clash = sorted(set(named) & set(theirs))",
    "check(not clash, f'no file named in the pending list is a path of the session\\'s staging list ({len(named)} named: {clash[:5]})')",
])
REPL = [
    (OLD_DOC, NEW_DOC),
    ('Usage: python3 -I check_last_map_p4b.py"""', 'Usage: python3 -I check_last_map_final.py"""'),
    ("OUT = open(os.path.join(A, 'last_map_p4b_check_output.txt'), 'x', encoding='utf-8')",
     "OUT = open(os.path.join(A, 'last_map_final_check_output.txt'), 'x', encoding='utf-8')"),
    ("open(os.path.join(A, 'last_map_p4.tsv'), encoding='utf-8')", "open(os.path.join(A, 'last_map.tsv'), encoding='utf-8')"),
    ("say(f'check_last_map_p4b.py -- {len(rows)} rows in A/last_map_p4.tsv')",
     "say(f'check_last_map_final.py -- {len(rows)} rows in A/last_map.tsv')"),
    (OLD_PEND, NEW_PEND),
]
out = src
for old, new in REPL:
    n = out.count(old)
    assert n == 1, f'replacement occurs {n} times, not once: {old[:80]!r}'
    out = out.replace(old, new)
assert all(ord(c) < 128 for c in out), 'not ASCII'
with open(os.path.join(A, 'check_last_map_final.py'), 'x', encoding='utf-8') as f:
    f.write(out)
print(f'{len(REPL)} replacements applied, each exactly once; A/check_last_map_final.py written ({len(out)} characters)')
