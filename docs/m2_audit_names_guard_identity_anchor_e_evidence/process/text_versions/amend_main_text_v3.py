# amend_main_text_v3.py -- Phase 4, step 1, before freezing: adds to the failure list of A/main_text_v3.md (not yet
# frozen) the subagent's one Phase 4 failure logged before the freezing (failures.txt, 19:38:07: a grep pattern
# rejected in the command that built the text). Only the paragraph "Failures, by party, ..." changes (one entry
# inserted, the paragraph re-wrapped); everything else is asserted identical. Rewrites main_text_v3.md (a text under
# development, rule 11) and APPENDS an amendment section to changes_main_v2_to_v3.txt (nothing there is replaced).
# Usage: python3 -I amend_main_text_v3.py A
import difflib, hashlib, sys, textwrap

A = sys.argv[1]
TXT, CHG = A + '/main_text_v3.md', A + '/changes_main_v2_to_v3.txt'
WIDTH = 117

raw_a = open(TXT, 'rb').read()
sha_a = hashlib.sha256(raw_a).hexdigest()
assert sha_a == '3ed3bdd809dc2242ddcd66ba54276d1c433bca4a97d102061928db22e5771ec8', sha_a
text_a = raw_a.decode('utf-8')
lines = text_a[:-1].split('\n')
assert len(lines) == 161, len(lines)

starts = [i for i, x in enumerate(lines) if x.startswith('Failures, by party, up to the freezing of this text;')]
assert len(starts) == 1, starts
s = starts[0]
e = s
while lines[e] != '':
    e += 1
par_a = ' '.join(lines[s:e])
after = "19:10:32, a command that failed on shell quoting before it ran anything (nothing written; rerun); "
entry = ("19:38:07, a pattern that the shell's `grep` rejected, in a check of the script that built this text "
         "(rerun with python); ")
assert par_a.count(after) == 1 and par_a.count('19:38:07') == 0
par_b = par_a.replace(after, after + entry)
new_par = textwrap.wrap(par_b, width=WIDTH, break_long_words=False, break_on_hyphens=False)
assert ' '.join(new_par).split() == par_b.split()
assert all(ord(c) < 128 for c in entry)
lines_b = lines[:s] + new_par + lines[e:]
text_b = '\n'.join(lines_b) + '\n'
assert text_b.split('Failures, by party, up to')[0] == text_a.split('Failures, by party, up to')[0]
assert text_b.split('Not claimed.')[1] == text_a.split('Not claimed.')[1]
long_b = [(i + 1, len(x)) for i, x in enumerate(lines_b) if len(x) > 120]
raw_b = text_b.encode('utf-8')
sha_b = hashlib.sha256(raw_b).hexdigest()

with open(TXT, 'wb') as f:
    f.write(raw_b)
diff = ''.join(difflib.unified_diff(text_a.splitlines(True), text_b.splitlines(True),
                                    'main_text_v3.md (as built, ' + sha_a[:8] + ')',
                                    'main_text_v3.md (amended, ' + sha_b[:8] + ')', n=0))
note = f"""
AMENDMENT BEFORE FREEZING (amend_main_text_v3.py). The build command of 19:36:53 also held a failed check of the
build script (failures.txt, logged 19:38:07); as the paragraph "Failures, by party." covers the list up to the
freezing of this text, that entry is added to it before the freezing. Nothing else changes.
main_text_v3.md as built: sha256 {sha_a}, {len(lines)} lines (its check: main_text_v3_check.txt).
main_text_v3.md amended:  sha256 {sha_b}, {len(lines_b)} lines (its check: main_text_v3_check_record.txt).
Lines over 120 characters after the amendment: {long_b}.
Unified diff, as built -> amended (no context lines):
"""
with open(CHG, 'a', encoding='utf-8') as f:
    f.write(note + diff)
print(f'{TXT}: amended; sha256 {sha_b}, {len(lines_b)} lines; over 120 characters: {long_b}')
