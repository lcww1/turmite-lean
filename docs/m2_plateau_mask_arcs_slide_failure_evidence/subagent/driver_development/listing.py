# listing.py -- a listing of a scratch directory under A: every entry (relative path, type, size, sha256 of files,
# modification time in nanoseconds), sorted; written to OUT. Reads only (besides writing OUT under A).
# Usage: python3 -I listing.py DIR OUT
import hashlib
import os
import sys

root, out_path = sys.argv[1], sys.argv[2]
A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
assert os.path.realpath(root).startswith(os.path.realpath(A) + os.sep), root
lines = []
st = os.lstat(root)
lines.append('. dir mtime_ns=%d' % st.st_mtime_ns)
for dirpath, dirnames, filenames in os.walk(root):
    dirnames.sort()
    for name in sorted(dirnames + filenames):
        path = os.path.join(dirpath, name)
        rel = os.path.relpath(path, root)
        st = os.lstat(path)
        if os.path.islink(path):
            lines.append('%s link -> %s' % (rel, os.readlink(path)))
        elif os.path.isdir(path):
            lines.append('%s dir mtime_ns=%d' % (rel, st.st_mtime_ns))
        else:
            with open(path, 'rb') as handle:
                digest = hashlib.sha256(handle.read()).hexdigest()
            lines.append('%s file size=%d sha256=%s mtime_ns=%d' % (rel, st.st_size, digest, st.st_mtime_ns))
with open(out_path, 'w', encoding='utf-8') as handle:
    handle.write('\n'.join(lines) + '\n')
print('\n'.join(lines))
