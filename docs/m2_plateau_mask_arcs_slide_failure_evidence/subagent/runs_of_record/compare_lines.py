# compare_lines.py -- compare two text files line by line (as bytes split at LF) and report every differing line:
# the line number and both versions. Reads only; prints. Starts no process.
# Usage: python3 -I compare_lines.py NEW OLD
import sys

new_path, old_path = sys.argv[1], sys.argv[2]
new = open(new_path, 'rb').read()
old = open(old_path, 'rb').read()
print('bytes: new %d, old %d; identical bytes: %s' % (len(new), len(old), new == old))
new_lines = new.split(b'\n')
old_lines = old.split(b'\n')
print('lines (LF-separated pieces): new %d, old %d' % (len(new_lines), len(old_lines)))
differences = 0
for k in range(max(len(new_lines), len(old_lines))):
    a = new_lines[k] if k < len(new_lines) else None
    b = old_lines[k] if k < len(old_lines) else None
    if a != b:
        differences += 1
        if differences <= 40:
            print('line %d differs:\n  new: %r\n  old: %r' % (k + 1, a, b))
print('differing lines: %d' % differences)
