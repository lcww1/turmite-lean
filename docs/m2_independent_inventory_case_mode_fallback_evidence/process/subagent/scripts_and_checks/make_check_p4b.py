"""make_check_p4b.py -- Phase 4 step 2 (correction F4-1): makes A/check_last_map_p4b.py from the Phase 3 checker
A/check_last_map.py by exact replacements, each of which must occur exactly once, so that the Phase 3 checks run
unchanged on the Phase 4 map. The changes: the names of the map, the pending list and the output; the docstring's
first lines and usage line; one added check (the report file is mapped exactly once); the line on destinations whose
name holds "report" no longer calls the report file pending. Writes A/check_last_map_p4b.py with mode 'x'. ASCII.
Usage: python3 -I make_check_p4b.py"""
import os

A = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
src = open(os.path.join(A, 'check_last_map.py'), encoding='utf-8').read()
NL = chr(10)
REPL = [
    ('"""check_last_map.py -- Phase 3 step 4: the checks of the placement-map DRAFT A/last_map_draft.tsv (made by' + NL +
     "make_last_map.py). Writes A/last_map_check_output.txt (mode 'x') and prints a summary. Reads the map, the pending list"
     + NL,
     '"""check_last_map_p4b.py -- Phase 4 step 2: check_last_map.py of Phase 3 with exactly these changes (applied by' + NL +
     'make_check_p4b.py): it checks A/last_map_p4.tsv and A/last_map_p4_pending.txt (made by make_last_map_p4.py), adds' + NL +
     'one check (the report file is mapped exactly once) and no longer calls the report file pending. Writes' + NL +
     "A/last_map_p4b_check_output.txt (mode 'x') and prints a summary. Reads the map, the pending list" + NL),
    ('Usage: python3 -I check_last_map.py"""', 'Usage: python3 -I check_last_map_p4b.py"""'),
    ("OUT = open(os.path.join(A, 'last_map_check_output.txt'), 'x', encoding='utf-8')",
     "OUT = open(os.path.join(A, 'last_map_p4b_check_output.txt'), 'x', encoding='utf-8')"),
    ("open(os.path.join(A, 'last_map_draft.tsv'), encoding='utf-8')",
     "open(os.path.join(A, 'last_map_p4.tsv'), encoding='utf-8')"),
    ("say(f'check_last_map.py -- {len(rows)} rows in A/last_map_draft.tsv')",
     "say(f'check_last_map_p4b.py -- {len(rows)} rows in A/last_map_p4.tsv')"),
    ("iso = [s for d, s in rows if '/iso/' in s or s.startswith('iif/w3/iso') or s.startswith('iif/w2/iso')]",
     "check(dests.count(REPORT) == 1, f'the report file is mapped exactly once ({[s for d, s in rows if d == REPORT]})')"
     + NL + "iso = [s for d, s in rows if '/iso/' in s or s.startswith('iif/w3/iso') or s.startswith('iif/w2/iso')]"),
    ("""say(f'  destinations whose name holds "report" (the report file itself is pending): {named}')""",
     """say(f'  destinations whose name holds "report": {named}')"""),
    ("open(os.path.join(A, 'last_map_pending.txt'), encoding='utf-8')",
     "open(os.path.join(A, 'last_map_p4_pending.txt'), encoding='utf-8')"),
]
out = src
for old, new in REPL:
    n = out.count(old)
    assert n == 1, f'replacement occurs {n} times, not once: {old[:80]!r}'
    out = out.replace(old, new)
assert all(ord(c) < 128 for c in out), 'not ASCII'
with open(os.path.join(A, 'check_last_map_p4b.py'), 'x', encoding='utf-8') as f:
    f.write(out)
print(f'{len(REPL)} replacements applied, each exactly once; A/check_last_map_p4b.py written ({len(out)} characters)')
