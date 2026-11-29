"""make_failures_and_reruns.py -- Phase 7 step 4: generates A/failures_and_reruns.txt (mode 'x') from the subagent's
logs: those of Phases 1 to 4 in A (A/failures.txt, A/conduct.txt and their _r2, _r3, _r4 forms) and the snapshots of
Phases 5 to 7 in A/snap_p7/ (taken when the staging tree was built). It copies, verbatim and in the order of the logs,
every failure log (the failed or rerun commands) and every conduct log (breaches, harness displays, the context
compactions), each under the name of its log; then it lists the labelled entries (F..., B..., H..., C-...) with the
first 150 characters of the line that holds each label. Nothing is judged or reworded here: the logs are the record.
ASCII. Usage: python3 -I make_failures_and_reruns.py"""
import os, re

A = os.path.dirname(os.path.realpath(os.path.abspath(__file__)))
SNAP = os.path.join(A, 'snap_p7')
SOURCES = [('Phase 1', os.path.join(A, 'failures.txt'), os.path.join(A, 'conduct.txt')),
           ('Phase 2', os.path.join(A, 'failures_r2.txt'), os.path.join(A, 'conduct_r2.txt')),
           ('Phase 3', os.path.join(A, 'failures_r3.txt'), os.path.join(A, 'conduct_r3.txt')),
           ('Phase 4', os.path.join(A, 'failures_r4.txt'), os.path.join(A, 'conduct_r4.txt')),
           ('Phase 5', os.path.join(SNAP, 'failures_r5.txt'), os.path.join(SNAP, 'conduct_r5.txt')),
           ('Phase 6', os.path.join(SNAP, 'failures_r6.txt'), os.path.join(SNAP, 'conduct_r6.txt')),
           ('Phase 7', os.path.join(SNAP, 'failures_r7.txt'), os.path.join(SNAP, 'conduct_r7.txt'))]
PATS = [r'^\[(B\d?-\d)\]', r'\[(B\d-\d)\] BREACH', r'^\[(H-\d)\]', r'\[(H-r\d-\d)\]', r'^(F\d?-\d)\b',
        r'\b(C-\d) CONTEXT COMPACTION', r'^(C-\d) \(logged', r'\b(B\d-\d) \(possible\)']
out = open(os.path.join(A, 'failures_and_reruns.txt'), 'x', encoding='utf-8')
out.write("failures_and_reruns.txt -- the subagent's failures, reruns and breaches, and its records of harness displays "
          "and of its context\ncompactions, copied verbatim from its logs by make_failures_and_reruns.py (Phases 1 to 4 "
          "from the logs, Phases 5 to 7\nfrom their snapshots taken when the staging tree was built).\n\n")
labels = []
for phase, flog, clog in SOURCES:
    for kind, path in (('failure log', flog), ('conduct log', clog)):
        text = open(path, encoding='utf-8').read()
        lines = text.rstrip('\n').split('\n')
        out.write(f'===== {phase}, {kind} {os.path.basename(path)} ({len(lines)} lines) =====\n')
        out.write(text if text.endswith('\n') else text + '\n')
        out.write('\n')
        for l in lines:
            found = []
            for p in PATS:
                for m in re.finditer(p, l):
                    if m.group(1) not in found:
                        found.append(m.group(1))
            for lab in found:
                labels.append((phase, lab, os.path.basename(path), l[:150]))
out.write('===== the labelled entries (each label once per line, with the first 150 characters of its line) =====\n')
for phase, lab, name, head in labels:
    out.write(f'{phase:8} {lab:8} {name:16} {head}\n')
out.close()
print(f'failures_and_reruns.txt written: {len(SOURCES) * 2} logs copied, {len(labels)} labels listed: '
      + ' '.join(lab for _, lab, _, _ in labels))
