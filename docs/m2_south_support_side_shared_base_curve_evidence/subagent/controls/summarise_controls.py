"""Text processing only (Phase 2 subagent scratch): write controls/results.txt from controls/raw_log.txt (the commands
and exit statuses that my Bash commands recorded), the first line of each control's standard error (or, without one,
of its standard output), the manifest of make_controls.py and the requirement of each control. Starts no process."""
C = '/private/tmp/claude-501/s/287161708042/scratchpad/ssc/controls/'

REQUIRED = {
    'C01': (0, 'Kernel dependency audit passed'), 'C02': (1, 'W5'), 'C03': (1, 'W3'), 'C04a': (1, 'W4'),
    'C04b': (1, 'W4'), 'C05': (1, 'W9'), 'C06': (1, 'W9'), 'C07': (1, 'W8'), 'C08': (1, 'W9'), 'C09': (1, 'W7'),
    'C10a': (1, 'W10'), 'C10b': (1, 'W10'), 'C10c': (1, 'W10'), 'C10d': (1, 'W10'), 'C11a': (1, 'W11'),
    'C11b': (1, 'W11'), 'C11c': (1, 'W11'), 'C12a': (1, 'W8'), 'C12b': (1, 'W8'), 'C12c': (1, 'W8'),
    'C13': (0, 'Proof-source scan passed'), 'C14a': (1, "forbidden token 'sorry'"),
    'C14b': (1, "forbidden token 'native_decide'"), 'C14c': (1, "forbidden token 'set_option'"),
    'C14d': (1, "forbidden token 'def'"), 'C14e': (1, "forbidden token 'theorem extra_public'"),
    'C14f': (1, "forbidden token '@['"), 'C14g': (0, 'Proof-source scan passed'),
    'C14h': (1, "forbidden token 'theorem extra_public'"), 'C15': (2, 'refused (exists)'),
    'C16': (2, 'refused (marker)'), 'C17a': (None, 'report'), 'C17b': (None, 'report'), 'C17c': (1, 'W10'),
    'C17d': (1, 'W10'), 'C17e': (1, 'W4'), 'C17f': (1, 'W4'),
    'C18': (None, 'report'), 'C19': (1, 'W2'), 'C20': (1, 'W6'), 'C21': (1, 'W1'),
    'C22': (1, "forbidden token 'axiom'"),
}

notes = {}
for line in open(C + 'manifest.txt', encoding='utf-8').read().split('\n')[2:]:
    if ' | ' in line:
        name, note = line.split(' | ', 1)
        notes[name.split('_')[0]] = note
notes['C13'] = 'the two genuine modules (as modules) and the two driver Lean files of the new folder (as drivers)'
notes['C15'] = 'the shell script with the destination of the successful development run 1 (dev_evidence_1)'
notes['C16'] = 'the shell script with the destination dev_evidence_1/nested'

commands, exits, order = {}, {}, []
for line in open(C + 'raw_log.txt', encoding='utf-8').read().split('\n'):
    if ' | ' in line and line.split(' | ', 1)[0] in REQUIRED:
        cid, command = line.split(' | ', 1)
        commands[cid] = command
        order.append(cid)
    elif ' exit ' in line and line.split(' exit ')[0] in REQUIRED:
        cid, status = line.split(' exit ')
        exits[cid] = int(status)


def first_line(cid):
    for suffix in ('.err', '.out'):
        text = open(C + cid + suffix, encoding='utf-8').read()
        if text:
            return text.split('\n')[0]
    return '(no output)'


rows = []
for cid in order:
    status, needle = REQUIRED[cid]
    line = first_line(cid)
    if status is None:
        verdict = 'report'
    else:
        verdict = 'as required' if exits[cid] == status and needle in line else 'NOT as required'
    rows.append((cid, notes.get(cid, ''), commands[cid], exits[cid], line, needle if status is None else
                 'exit %d, %s' % (status, needle), verdict))

with open(C + 'results.txt', 'x', encoding='utf-8') as handle:
    handle.write('control | what was changed | command | exit status | first diagnostic line | required | verdict\n')
    for row in rows:
        handle.write('%s | %s | %s | %d | %s | %s | %s\n' % row)
for cid, note, command, status, line, need, verdict in rows:
    print('%s | exit %d | %s | %s' % (cid, status, verdict, line[:200]))
print('controls:', len(rows), '; as required:', sum(1 for r in rows if r[6] == 'as required'),
      '; report:', sum(1 for r in rows if r[6] == 'report'), '; NOT as required:',
      sum(1 for r in rows if r[6] == 'NOT as required'))
