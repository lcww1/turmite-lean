"""Assemble A/controls/results.txt from the manifest, the recorded commands and exit statuses and the captured outputs.

Text processing only (python3 -I; starts no process). For each control: the command as run, the exit status, the first
line of the diagnostic (standard error when the status is not 0, else standard output), the expectation from the
manifest, and whether the result is as required (exit status and diagnostic label both).
"""

import re
import sys

C = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs/controls'


def first_line(path):
    try:
        text = open(path, encoding='utf-8').read()
    except OSError:
        return '(no file)'
    return text.split('\n', 1)[0] if text else '(empty)'


def main():
    manifest = [line.split('\t') for line in open(C + '/manifest.txt', encoding='utf-8').read().splitlines()]
    exits = dict(line.split(' ') for line in open(C + '/exits.txt', encoding='utf-8').read().splitlines())
    commands = dict(line.split('\t', 1) for line in open(C + '/commands.txt', encoding='utf-8').read().splitlines())
    out = ['control\texit\texpected exit\texpected label\tas required\tfirst diagnostic line\twhat was changed\tcommand']
    bad = []
    for cid, what, exp_exit, label in manifest:
        status = exits.get(cid, '(not run)')
        diag = first_line(C + '/' + cid + ('.err' if status != '0' else '.out'))
        if label.startswith('W'):
            ok_label = bool(re.match(r'(' + label + r'):', diag))
        elif label == 'PASS lines':
            ok_label = diag.startswith('Kernel dependency audit passed')
        elif label == 'scan passed':
            ok_label = diag.startswith('Proof-source scan passed')
        elif label == 'scan: forbidden token':
            ok_label = diag.startswith('scan: ') and 'forbidden token' in diag
        elif label == 'scan result reported':
            ok_label = True
        else:
            ok_label = label in diag
        ok_exit = exp_exit == 'report' or status == exp_exit
        verdict = 'yes' if (ok_exit and ok_label) else 'NO'
        if verdict == 'NO':
            bad.append(cid)
        out.append('\t'.join([cid, status, exp_exit, label, verdict, diag, what, commands.get(cid, '(none)')]))
    out.append('SUMMARY: %d controls; as required: %d; not as required: %s' % (len(manifest), len(manifest) - len(bad),
                                                                         ', '.join(bad) if bad else 'none'))
    with open(C + '/results.txt', 'x', encoding='utf-8') as handle:
        handle.write('\n'.join(out) + '\n')
    for line in out:
        cols = line.split('\t')
        print('\t'.join(cols[:6]) if len(cols) > 6 else line)
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
