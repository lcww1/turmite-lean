"""Phase 3 (text only): compare two run outputs line by line.

Usage: python3 -I compare_lines.py NEW_OUTPUT OLD_OUTPUT
Prints the line counts, whether the two are byte-identical, and every position where they differ (line number, the
new line, the old line); positions beyond the shorter file are listed as missing on one side.
"""
import sys

new_path, old_path = sys.argv[1:3]
new = open(new_path, 'rb').read()
old = open(old_path, 'rb').read()
print('new:', new_path, len(new), 'bytes', new.count(b'\n'), 'LF')
print('old:', old_path, len(old), 'bytes', old.count(b'\n'), 'LF')
print('byte-identical:', new == old)
a = new.decode('utf-8', 'replace').split('\n')
b = old.decode('utf-8', 'replace').split('\n')
diffs = 0
for k in range(max(len(a), len(b))):
    x = a[k] if k < len(a) else None
    y = b[k] if k < len(b) else None
    if x != y:
        diffs += 1
        print('line %d differs:' % (k + 1))
        print('  new: %r' % x)
        print('  old: %r' % y)
print('differing line positions:', diffs)
