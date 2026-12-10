"""compare_outputs.py (subagent scratch, Phase 3). It reads files, hashes and compares; the ONLY process it starts is
`git -C /Users/liamwelsh/Claude/turmite-lean cat-file blob <BASE>:<folder>/<name>` (read-only), as the Phase 3 brief
allows; it writes nothing. Usage:
  python3 -I compare_outputs.py DEST FOLDER NAME...
DEST is the absolute path of a run's destination; FOLDER the folder of the previous evidence relative to the
repository root, as in the object names <BASE>:<FOLDER>/<NAME>; NAME... the expected names.
It prints: the listing of DEST (every entry with size and mode), whether DEST holds exactly the expected names, and for
each expected name its bytes, its sha256, whether it equals byte for byte the working-tree file
/Users/liamwelsh/Claude/turmite-lean/<FOLDER>/<NAME>, and whether its sha256 equals the sha256 of the baseline blob.
Exit status 0 when everything is identical, 1 otherwise."""
import hashlib
import os
import stat
import subprocess
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean'
BASE = '0a9680affec2892970485187bed6015164346875'


def main():
    dest, folder, names = sys.argv[1], sys.argv[2], sys.argv[3:]
    entries = sorted(os.listdir(dest))
    print(f'listing of {dest}: {len(entries)} entries (name, bytes, mode, type)')
    for entry in entries:
        info = os.lstat(os.path.join(dest, entry))
        kind = 'file' if stat.S_ISREG(info.st_mode) else 'NOT A REGULAR FILE'
        print(f'  {entry} {info.st_size} {oct(info.st_mode & 0o7777)} {kind}')
    exact = sorted(names) == entries
    print(f'exactly the {len(names)} expected names, nothing else: {exact}')
    everything = exact
    print('name | bytes | sha256 | identical to the working-tree file | identical to the baseline blob')
    for name in names:
        data = open(os.path.join(dest, name), 'rb').read()
        digest = hashlib.sha256(data).hexdigest()
        tree_path = os.path.join(REPO, folder, name)
        same_tree = os.path.isfile(tree_path) and open(tree_path, 'rb').read() == data
        result = subprocess.run(['git', '-C', REPO, 'cat-file', 'blob', f'{BASE}:{folder}/{name}'],
                                capture_output=True)
        blob_digest = hashlib.sha256(result.stdout).hexdigest() if result.returncode == 0 else None
        same_blob = blob_digest == digest
        everything = everything and same_tree and same_blob
        note = '' if result.returncode == 0 else f' (git cat-file exit {result.returncode})'
        print(f'{name} | {len(data)} | {digest} | {"yes" if same_tree else "no"} | {"yes" if same_blob else "no"}{note}')
    print(f'ALL IDENTICAL: {everything}')
    return 0 if everything else 1


sys.exit(main())
