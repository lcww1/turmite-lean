"""Phase 3 (text only; starts no process): compare the outputs of a run of record with named reference files.

Usage: python3 -I compare_named.py DEST REFDIR NAMES_FILE BLOB_DIGESTS_FILE

DEST              the destination of the run (its entries are listed: they must be exactly the names);
REFDIR            the folder of the reference files; only the NAMED files are opened, the folder is never listed;
NAMES_FILE        one name per line;
BLOB_DIGESTS_FILE lines "<sha256>  <name>", the digests of the parent blobs, written by shell commands
                  (git cat-file blob <BASE>:<path> | shasum -a 256), one per name.
Prints a table: name, bytes, sha256, identical to the reference file (byte for byte), identical to the parent blob
(sha256 equal), and a summary line.
"""
import hashlib
import os
import sys

dest, refdir, names_file, blobs_file = sys.argv[1:5]
names = [ln.strip() for ln in open(names_file, encoding='utf-8') if ln.strip()]
blobs = {}
for ln in open(blobs_file, encoding='utf-8'):
    ln = ln.rstrip('\n')
    if not ln:
        continue
    digest, name = ln.split('  ', 1)
    assert name not in blobs, name
    blobs[name] = digest
entries = sorted(os.listdir(dest))
print('destination:', dest)
print('entries: %d; names expected: %d; the entries are exactly the names: %s' % (
    len(entries), len(names), entries == sorted(names)))
extra = sorted(set(entries) - set(names))
missing = sorted(set(names) - set(entries))
if extra:
    print('entries that are not expected names:', extra)
if missing:
    print('expected names missing:', missing)
print('name\tbytes\tsha256\tidentical to the reference file\tidentical to the parent blob')
same_ref = same_blob = 0
for name in names:
    data = open(os.path.join(dest, name), 'rb').read()
    ref = open(os.path.join(refdir, name), 'rb').read()
    digest = hashlib.sha256(data).hexdigest()
    a = data == ref
    b = blobs.get(name) == digest
    same_ref += a
    same_blob += b
    print('%s\t%d\t%s\t%s\t%s' % (name, len(data), digest, 'yes' if a else 'NO', 'yes' if b else 'NO'))
print('identical to the reference file: %d of %d; identical to the parent blob: %d of %d' % (
    same_ref, len(names), same_blob, len(names)))
