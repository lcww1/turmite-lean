"""failures_and_reruns_gen_v2.py -- the second version of failures_and_reruns_gen.py: the first version plus one
argument, the path of the session's list. It writes the subagent's part exactly as the first version does (every
entry of the subagent's failures.txt and conduct.txt that carries a clock reading ("[Day Mon DD HH:MM:SS UTC YYYY]
..."), in time order, with its source file; the untimed entries listed first; nothing reworded), and then, under a
heading that marks it as stated by the session, the bytes of the session's list unchanged. The output is opened with
mode 'x' (a new version gets a new name). Usage:
python3 -I failures_and_reruns_gen_v2.py FAILURES_TXT CONDUCT_TXT OUT_TXT SESSION_LIST
"""
import hashlib, os, re, sys, time

failures, conduct, out, session_list = sys.argv[1:5]
stamp = re.compile(r'^\[(\w{3} \w{3} +\d+ \d\d:\d\d:\d\d UTC \d{4})\] (.*)$')
timed, untimed = [], []
for label, path in (('failures.txt', failures), ('conduct.txt', conduct)):
    for line in open(path, encoding='utf-8').read().splitlines():
        if not line.strip():
            continue
        m = stamp.match(line)
        if m:
            t = time.strptime(m.group(1).replace('  ', ' '), '%a %b %d %H:%M:%S UTC %Y')
            timed.append((time.mktime(t), m.group(1), label, m.group(2)))
        else:
            untimed.append((label, line))
timed.sort(key=lambda e: e[0])
session_bytes = open(session_list, 'rb').read()
with open(out, 'x', encoding='utf-8') as f:
    f.write('failures_and_reruns.txt -- the subagent\'s failures, reruns, breaches and harness displays, quoted from its\n'
            f'logs (failures.txt, conduct.txt) by failures_and_reruns_gen.py; {len(timed)} timed entries, '
            f'{len(untimed)} untimed lines.\n\n')
    f.write('UNTIMED (headers and the initial harness display):\n')
    for label, line in untimed:
        f.write(f'  [{label}] {line}\n')
    f.write('\nTIMED, in time order:\n')
    for _, t, label, text in timed:
        f.write(f'  {t} [{label}] {text}\n')
heading = ('\nSTATED BY THE SESSION (the orchestrating Claude Fable 5.2 session), not by the subagent: its own list,\n'
           f'appended below unchanged, byte for byte, from {os.path.basename(session_list)}\n'
           f'({len(session_bytes)} bytes, sha256 {hashlib.sha256(session_bytes).hexdigest()}) by '
           'failures_and_reruns_gen_v2.py.\n'
           'Everything above this heading is the subagent\'s part, written as the first version writes it.\n\n')
with open(out, 'ab') as f:
    f.write(heading.encode('utf-8'))
    f.write(session_bytes)
print(f'{out}: {len(timed)} timed entries, {len(untimed)} untimed lines; then the session\'s list, '
      f'{len(session_bytes)} bytes, appended unchanged')
