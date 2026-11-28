# check_last_map_final.py -- Phase 5 second part, step 4: checks the final map A/last_map_final.tsv before the tree is
# built from it. Every line has two fields; no path twice; every path is the report file or lies in the evidence
# folder; no path is one of the session's manifest or one of the thirteen outputs; no forbidden suffix; every source
# exists (the output of this check excepted: it is written last); every line of the Phase 3 map is carried over (the
# report's source changed to the third version); the report's source is main_text_v3.md. Reads only; prints its result.
# Usage: python3 -I check_last_map_final.py SP SESSION_MANIFEST THIRTEEN_REF OWN_OUTPUT_SOURCE
import os, sys

SP, sman, ref13, own = sys.argv[1:5]
EVP = 'docs/m2_audit_names_guard_identity_anchor_e_evidence/'
RPT = 'docs/m2_audit_names_guard_identity_anchor_e_report.md'
FORBIDDEN = ('.lean', '.olean', '.ilean', '.ndjson')
problems = []
lines = open(SP + '/nfa/last_map_final.tsv', encoding='utf-8').read().splitlines()
ent = [l.split('\t') for l in lines]
bad = [i + 1 for i, e in enumerate(ent) if len(e) != 2]
if bad:
    problems.append(f'lines without exactly two fields: {bad}')
ent = [e for e in ent if len(e) == 2]
paths = [p for p, _ in ent]
src = dict(ent)
if len(set(paths)) != len(paths):
    problems.append('a path twice')
sess = {l.split('  ')[2] for l in open(sman, encoding='utf-8').read().splitlines() if l.strip()}
thirteen = {EVP + l.split('  ')[2] for l in open(ref13, encoding='utf-8').read().splitlines() if l.strip()}
for p in paths:
    if p != RPT and not p.startswith(EVP):
        problems.append('outside the report file and the evidence folder: ' + p)
    if p in sess:
        problems.append('a path of the session manifest: ' + p)
    if p in thirteen:
        problems.append('one of the thirteen outputs: ' + p)
    if p.endswith(FORBIDDEN):
        problems.append('forbidden suffix: ' + p)
    if src[p] != own and not os.path.isfile(os.path.join(SP, src[p])):
        problems.append('source missing: ' + src[p])
old = [l.split('\t') for l in open(SP + '/nfa/last_map.tsv', encoding='utf-8').read().splitlines() if l.strip()]
for p, s in old:
    want = 'nfa/main_text_v3.md' if p == RPT else s
    if src.get(p) != want:
        problems.append('a line of the Phase 3 map not carried over: ' + p)
if src.get(RPT) != 'nfa/main_text_v3.md':
    problems.append('the report source is not nfa/main_text_v3.md')
in_ev = sum(1 for p in paths if p.startswith(EVP))
print(f'last_map_final.tsv: {len(paths)} lines (the report file and {in_ev} files of the evidence folder); '
      f'{len(old)} lines of the Phase 3 map carried over; session manifest: {len(sess)} paths, overlap 0 expected; '
      f'thirteen outputs: {len(thirteen)}')
print('problems: ' + (str(len(problems)) + ' ' + '; '.join(problems) if problems else '0'))
print('RESULT: ' + ('PASS' if not problems else 'FAIL'))
sys.exit(0 if not problems else 1)
