"""Phase 3 comparison table (maker: the subagent). Text processing only; it starts no process.

For one destination of a run of record: the listing of its entries must be exactly the expected names; for each
expected name it reports bytes and sha256 of the destination file, whether the bytes equal the working-tree file of the
compare folder (the same test as cmp), and whether the sha256 equals that of the baseline blob, read from
/private/tmp/claude-501/s/287161708042/scratchpad/lvs/p3_baseline_blob_sha256.txt (digests of the blobs of
a3d09ee7552b9c49e2bb9e47fb9b5db48547c471, computed with git cat-file before run 1).
The compare folder is given as an absolute path in the worktree; its path in the tree (the key of the digest list) is
derived by removing the worktree prefix, so that no command names a repository path in relative form.
Usage: python3 -I compare_run.py DESTINATION COMPARE_FOLDER_ABSOLUTE NAME,NAME,... OUTFILE
"""
import hashlib
import os
import sys

WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean/'
dest, folder, names_csv, out = sys.argv[1:5]
assert folder.startswith(WT), folder
rel_folder = folder[len(WT):].rstrip('/')
base = {}
with open('/private/tmp/claude-501/s/287161708042/scratchpad/lvs/p3_baseline_blob_sha256.txt', encoding='utf-8') as h:
    for line in h:
        digest, path = line.rstrip('\n').split(' ', 1)
        base[path] = digest
names = names_csv.split(',')
listing = sorted(os.listdir(dest))
lines = [f'destination: {dest}', f'entries: {len(listing)}; exactly the expected names: {listing == sorted(names)}',
         'name | bytes | sha256 | identical to the working-tree file | identical to the baseline blob']
all_ok = listing == sorted(names)
for name in names:
    with open(os.path.join(dest, name), 'rb') as h:
        data = h.read()
    digest = hashlib.sha256(data).hexdigest()
    with open(os.path.join(folder, name), 'rb') as h:
        same_tree = h.read() == data
    same_blob = base[rel_folder + '/' + name] == digest
    all_ok = all_ok and same_tree and same_blob
    lines.append(f'{name} | {len(data)} | {digest} | {"yes" if same_tree else "NO"} | {"yes" if same_blob else "NO"}')
lines.append(f'ALL IDENTICAL: {all_ok}')
with open(out, 'x', encoding='utf-8') as h:
    h.write('\n'.join(lines) + '\n')
print('\n'.join(lines))
