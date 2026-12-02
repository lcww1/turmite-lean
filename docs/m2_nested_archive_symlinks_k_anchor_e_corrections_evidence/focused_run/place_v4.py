"""place_v4.py -- step 2 of brief_nsc_phase2.md: writes the accepted version (candidate v4) into the ONE repository file
scripts/plateau_slide_failure/verify_plateau_slide_failure.sh, in place (the same inode; the mode, 644, kept), after
checking the sha256 of the accepted bytes and of the file as it stands (the placed script of c03ea00f); then reads the
file back and compares it with the accepted bytes. Its record goes to A/run/placement.txt (exclusive create, opened
BEFORE the repository file is touched). Starts no process. Usage: python3 -I place_v4.py"""
import hashlib
import os
import stat
import time

A = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
     'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/nsc')
SRC = A + '/guard/verify_plateau_slide_failure_candidate_v4.sh'
SRC_SHA = '8fc29649bba6bc778f36d3669d2d09c6a7c0866bc202957c2fdd82b5730edb9f'
DST = '/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_slide_failure/verify_plateau_slide_failure.sh'
BASE_SHA = 'f593776f6af0877053b3d47bfbd3232c676047216df55d0ba6bf9d6d95deb39c'
REC = A + '/run/placement.txt'


def sha(b):
    return hashlib.sha256(b).hexdigest()


def stamp():
    return time.strftime('%Y-%m-%d %H:%M:%S UTC', time.gmtime())


rec = open(REC, 'x', encoding='utf-8')
lines = [f'place_v4.py -- {stamp()}']
src = open(SRC, 'rb').read()
assert sha(src) == SRC_SHA, 'the accepted version is not 8fc29649...'
lines.append(f'accepted version {SRC}: {len(src)} bytes, sha256 {sha(src)} (checked)')
st0 = os.lstat(DST)
assert stat.S_ISREG(st0.st_mode), 'the repository file is not a regular file'
assert stat.S_IMODE(st0.st_mode) == 0o644, f'the repository file mode is {oct(stat.S_IMODE(st0.st_mode))}, not 644'
before = open(DST, 'rb').read()
assert sha(before) == BASE_SHA, 'the repository file is not the placed script of c03ea00f'
lines.append(f'before: {DST}: {len(before)} bytes, sha256 {sha(before)} (= the base, checked), mode '
             f'{oct(stat.S_IMODE(st0.st_mode))}, inode {st0.st_ino}')
with open(DST, 'wb') as f:
    f.write(src)
st1 = os.lstat(DST)
after = open(DST, 'rb').read()
same = after == src
lines.append(f'after:  {DST}: {len(after)} bytes, sha256 {sha(after)}, mode {oct(stat.S_IMODE(st1.st_mode))}, inode '
             f'{st1.st_ino}; read back equal to the accepted bytes: {same}; mode kept: '
             f'{stat.S_IMODE(st1.st_mode) == 0o644}; same inode: {st1.st_ino == st0.st_ino}')
lines.append('RESULT: ' + ('PLACED' if same and sha(after) == SRC_SHA and stat.S_IMODE(st1.st_mode) == 0o644
                           else 'NOT AS EXPECTED'))
rec.write('\n'.join(lines) + '\n')
rec.close()
print('\n'.join(lines))
