"""citation_check_B5_B7.py -- step 7: mechanical checks of OPEN/proposed_B5_B7.md against the report and the sources.
(1) each OLD block occurs exactly once in the report; (2) every quotation `...`[M2:path:L] or [M2:path:L1-L2] in the OLD
and NEW blocks occurs at the cited line(s) (white space normalised across a line range), and is located wherever else
it occurs in that file; (3) the commission's suggested sentence occurs verbatim in each NEW block; (4) counts of
sentences per NEW block. Opens only the report, the proposal, the commission and the cited files; refuses to open any
of the six closed Parity modules. Read only; prints its results.
Usage: python3 -I citation_check_B5_B7.py REPO PROPOSAL COMMISSION
"""
import os, re, sys

REPO, PROPOSAL, COMMISSION = sys.argv[1:4]
CLOSED = {'TurmiteLean/Parity/' + n + '.lean' for n in ('BlankReplayCandidates', 'BlankReplayCorrespondence',
          'BlankReplayCoverage', 'BlankReplayObservation', 'BlankReplayState', 'ReplayTraversal')}
report = open(os.path.join(REPO, 'docs/m2_verifier_repair_terminal_contact_report.md'), encoding='utf-8').read()
prop = open(PROPOSAL, encoding='utf-8').read().split('\n')
commission = open(COMMISSION, encoding='utf-8').read()

blocks = []
for i, l in enumerate(prop):
    if l in ('OLD:', 'NEW:'):
        blocks.append((l[:-1], i + 2, prop[i + 1]))
assert len(blocks) == 6, len(blocks)
print(f'{len(blocks)} blocks found in the proposal (OLD/NEW x 3), each one line')

for kind, ln, text in blocks:
    if kind == 'OLD':
        n = report.count(text)
        where = [j + 1 for j, l in enumerate(report.split('\n')) if text in l]
        print(f'OLD at proposal line {ln}: occurs {n} time(s) in the report; report line(s) {where}')

cite = re.compile(r'`([^`]+)`\[M2:([^\]:]+):(\d+)(?:-(\d+))?\]')
files = {}
for kind, ln, text in blocks:
    for m in cite.finditer(text):
        quote, path, a, b = m.group(1), m.group(2), int(m.group(3)), int(m.group(4) or m.group(3))
        assert path not in CLOSED, f'refused: {path} is a closed module'
        if path not in files:
            files[path] = open(os.path.join(REPO, path), encoding='utf-8').read().split('\n')
        lines = files[path]
        seg = ' '.join(x.strip() for x in lines[a - 1:b])
        ok = ' '.join(quote.split()) in ' '.join(seg.split())
        full = ' '.join(' '.join(x.strip() for x in lines).split())
        elsewhere = [k + 1 for k, x in enumerate(lines) if quote in x]
        print(f'{kind} (proposal line {ln}): `{quote}` [{path}:{a}{"-" + str(b) if b != a else ""}] -> '
              f'{"FOUND at the cited line(s)" if ok else "NOT at the cited line(s)"}; single lines holding it: {elsewhere}; '
              f'occurrences in the file (normalised): {full.count(" ".join(quote.split()))}')

suggested = 'The audit derives no shared anchor E that forces h_u(K) = h_v(K) from the equal base records.'
assert suggested in commission
for kind, ln, text in blocks:
    if kind == 'NEW':
        plain = text.replace('**', '')
        print(f'NEW (proposal line {ln}): the commission\'s sentence verbatim: {suggested in plain}; '
              f'lower-case form "the audit derives no shared anchor E that forces h_u(K) = h_v(K) from the equal base '
              f'records": {suggested[0].lower() + suggested[1:-1] in plain}')
        # sentences: split at ". " followed by an upper-case letter or a bold marker, outside backtick quotations
        stripped = re.sub(r'`[^`]*`\[[^\]]*\]', 'Q', plain)
        sentences = [s for s in re.split(r'(?<=[.:])\s+(?=[A-Z*])', stripped) if s.strip()]
        print(f'    {len(sentences)} sentence-like segments; those naming anchor (E) / E / node11 / decision cell: '
              f'{sum(1 for s in sentences if re.search(r"anchor \(E\)|anchor E|node11|decision cell|Anchor \(E\)", s))}')
for path, lines in files.items():
    print(f'cited file {path}: {len(lines) - 1 if lines[-1] == "" else len(lines)} lines')
