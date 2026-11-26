# diff_v1.py -- read-only unified diff of two text files; prints it and writes it to OUTFILE under A.
# Usage: python3 -I diff_v1.py OLD NEW OUTFILE
import difflib
import os
import sys

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/psa/'
old, new, outfile = sys.argv[1], sys.argv[2], sys.argv[3]
if not outfile.startswith(A) or os.path.exists(outfile):
    sys.exit('refusing: output outside A or already present')
a = open(old, encoding='utf-8').read().split('\n')
b = open(new, encoding='utf-8').read().split('\n')
lines = list(difflib.unified_diff(a, b, fromfile=old, tofile=new, n=0, lineterm=''))
with open(outfile, 'w', encoding='utf-8') as out:
    out.write('\n'.join(lines) + '\n')
print('diff lines: %d' % len(lines))
for ln in lines:
    print(ln)
