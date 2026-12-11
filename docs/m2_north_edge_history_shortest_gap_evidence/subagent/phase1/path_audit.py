"""Text processing only: list the non-absolute path-like tokens in my own log files (a self-audit against rule 1).

Reads the four logs under /private/tmp/claude-501/s/287161708042/scratchpad/neh and prints, per log, every line that
holds a token that looks like a file path or file name (it contains a slash, or ends in .lean, .txt, .py, .md, .sha256)
but does not start with a slash. It writes nothing.
"""
import re

A = '/private/tmp/claude-501/s/287161708042/scratchpad/neh'
LOGS = ('steps_log.txt', 'failures.txt', 'conduct.txt', 'clock.txt')
TOKEN = re.compile(r"[^\s'\"(),;:]+")
FILEISH = re.compile(r'(\.lean|\.txt|\.py|\.md|\.sha256)$')

total = 0
for name in LOGS:
    try:
        lines = open(A + '/' + name, encoding='utf-8').read().split('\n')
    except FileNotFoundError:
        print(name, 'absent')
        continue
    hits = []
    for k, line in enumerate(lines):
        bad = []
        for tok in TOKEN.findall(line):
            t = tok.rstrip('.')
            if t.startswith('/') or t.startswith('http'):
                continue
            if '/' in t and not re.fullmatch(r'[0-9/.-]+', t) or FILEISH.search(t):
                bad.append(t)
        if bad:
            hits.append((k + 1, bad))
    total += len(hits)
    print('%s: %d lines with non-absolute path-like tokens' % (name, len(hits)))
    for k, bad in hits:
        print('   line %d: %s' % (k, ', '.join(sorted(set(bad)))))
print('total lines:', total)
