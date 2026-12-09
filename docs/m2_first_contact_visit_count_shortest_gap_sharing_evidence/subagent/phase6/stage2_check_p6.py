"""Phase 6, Task B: the staging tree stage_2 and the report's second version, checked without changing anything.

Reads and hashes only; starts no process; writes only its output file (opened with 'x').
Usage: python3 -I stage2_check_p6.py <output file>

1. Every line of A/stage_2/MANIFEST.txt (sha256, size, destination, source; fields separated by two spaces) is
   matched by the file A/stage_2/place/<destination>: same size and same sha256.
2. The set of files under A/stage_2/place equals the set of the manifest's destinations; no symbolic link, no other
   file type; the mode of every file.
3. The manifest's destinations equal the destinations of A/stage_map_2.tsv.
4. The sha256 of A/stage_map_2.tsv, A/stage_2/MANIFEST.txt and A/stage_2/left_out.txt against the Phase 5 hand-back.
5. The sha256, size and line count of A/final/main_text_v2.md against the brief's digest.
"""
import hashlib
import os
import stat
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/fcv'
PLACE = A + '/stage_2/place'
EXPECTED = {
    A + '/stage_map_2.tsv': '614ba186bf97d73159761bfdae252c1a7edce203cc75be01a7a4badff7d820b5',
    A + '/stage_2/MANIFEST.txt': 'f94856249bbd84070aab5b9285ab8474f605b6419c7a5b71dd93a800031c3035',
    A + '/stage_2/left_out.txt': 'e1be6316956c63a422e332f5f2a213e9b5b62b0c5f17ae8e7b0ef0a5252b80e2',
    A + '/final/main_text_v2.md': '03dec9fa66f3ae602d222e8846ca07a2019c987ad724322ec7a5b39582966068',
}
out = open(sys.argv[1], 'x', encoding='utf-8')


def say(s=''):
    out.write(s + '\n')


def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


with open(A + '/stage_2/MANIFEST.txt', encoding='utf-8') as f:
    mlines = [line.rstrip('\n') for line in f if line.strip()]
say('1. manifest lines: %d; first line: %s' % (len(mlines), mlines[0][:200]))
mdest = {}
bad = []
total = 0
for line in mlines:
    parts = line.split('  ', 3)
    if len(parts) != 4:
        bad.append('MALFORMED: ' + line[:200])
        continue
    digest, size, dest, source = parts
    if dest in mdest:
        bad.append('DUPLICATE DESTINATION: ' + dest)
    mdest[dest] = (digest, int(size))
    p = os.path.join(PLACE, dest)
    if not os.path.isfile(p):
        bad.append('MISSING: ' + dest)
        continue
    st = os.lstat(p)
    if st.st_size != int(size):
        bad.append('SIZE %d != %s: %s' % (st.st_size, size, dest))
    d2 = sha(p)
    if d2 != digest:
        bad.append('SHA256 differs: ' + dest)
    total += st.st_size
say('   lines matched by their file (size and sha256): %d of %d; bytes %d' % (len(mlines) - len(bad), len(mlines), total))
for b in bad:
    say('   ' + b)

found = set()
others = []
modes = {}
for root, dirs, files in os.walk(PLACE):
    for name in dirs + files:
        p = os.path.join(root, name)
        st = os.lstat(p)
        rel = os.path.relpath(p, PLACE)
        if stat.S_ISLNK(st.st_mode):
            others.append('LINK: ' + rel)
        elif stat.S_ISREG(st.st_mode):
            found.add(rel)
            m = oct(stat.S_IMODE(st.st_mode))
            modes[m] = modes.get(m, 0) + 1
        elif not stat.S_ISDIR(st.st_mode):
            others.append('OTHER TYPE: ' + rel)
say('2. files under place/: %d; modes %s; links or other types: %d' % (len(found), modes, len(others)))
for o in others:
    say('   ' + o)
say('   only under place/: %d; only in the manifest: %d; set equal: %s'
    % (len(found - set(mdest)), len(set(mdest) - found), found == set(mdest)))
for d in sorted(found - set(mdest)):
    say('   ONLY UNDER PLACE: ' + d)
for d in sorted(set(mdest) - found):
    say('   ONLY IN MANIFEST: ' + d)

with open(A + '/stage_map_2.tsv', encoding='utf-8') as f:
    tdest = [line.rstrip('\n').split('\t')[0] for line in f if line.strip()]
say('3. map lines: %d; distinct destinations: %d; equal to the manifest destinations: %s'
    % (len(tdest), len(set(tdest)), set(tdest) == set(mdest)))

say('4./5. digests:')
for p, e in EXPECTED.items():
    d = sha(p)
    with open(p, 'rb') as f:
        data = f.read()
    say('   %s  %s  %d bytes, %d lines  %s' % ('EQUAL' if d == e else 'DIFFERENT', d, len(data), data.count(b'\n'), p))
out.close()
