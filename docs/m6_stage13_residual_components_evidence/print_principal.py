"""Prints, to the terminal only, chosen statements of the m6-stage13-residual-components milestone as the Lean
elaborator printed them in the conformance output (conf/statement_conformance_output.txt), each joined to one line and
re-wrapped at 110 characters (continuation lines indented by four spaces), with the label and name taken from the
comment line before the matching `#check` of conf/statement_conformance.lean. Reads those two files only (printed at the
end); writes nothing; computes nothing about cells, curves, laps, walks or configurations.
Usage: python3 -I print_principal.py <conf dir> <label> [<label> ...]   (labels such as S42)"""
import re
import sys
import textwrap

conf = sys.argv[1]
want = sys.argv[2:]
opened = []


def rd(p):
    opened.append(p)
    return open(p, encoding='utf-8').read()


src = rd(conf + '/statement_conformance.lean').split('\n')
out = rd(conf + '/statement_conformance_output.txt').split('\n')
labels = []
last = None
for line in src:
    m = re.match(r'^-- \[([DS]\d+)\] (\S+?):', line)
    if m:
        last = (m.group(1), m.group(2))
    if line.startswith('#check'):
        labels.append(last)
msgs = []
for line in out:
    if not line.strip():
        continue
    if line[0] in ' \t':
        msgs[-1] += ' ' + line.strip()
    else:
        msgs.append(line.strip())
assert len(msgs) == len(labels) == 52, (len(msgs), len(labels))
by = {}
for (lab, name), msg in zip(labels, msgs):
    by.setdefault(lab, []).append((name, msg))
for lab in want:
    for name, msg in by[lab]:
        body = re.sub(r' : Prop$', '', msg)
        text = '[%s] %s : %s' % (lab, name, body)
        for l in textwrap.wrap(text, width=110, subsequent_indent='    ', break_long_words=False,
                               break_on_hyphens=False):
            print(l)
        print()
print('files opened:')
for p in opened:
    print('  ' + p)
