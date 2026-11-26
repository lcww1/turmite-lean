# append_once_v1.py -- Phase 2, step 2: append one pinned section to one pinned report, exactly once.
# Usage: python3 -I append_once_v1.py TARGET_REL SECTION_PATH BEFORE_SIZE BEFORE_SHA SECTION_SIZE SECTION_SHA AFTER_SIZE
# Checks the target and the section against the pinned sizes and sha256 values BEFORE writing; refuses (writing
# nothing) on any mismatch; then opens the target ONCE in append mode (unbuffered) and writes the section bytes
# with ONE write call; then re-reads the target and checks the size, the prefix sha256 and the suffix sha256.
# It rewrites, copies over, moves or chmods nothing, and starts no process.
import hashlib
import sys

REPO = '/Users/liamwelsh/Claude/turmite-lean/'
IN2 = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/psa_inputs_phase2/'
ALLOWED = ('docs/m2_growth_clock_integration_report.md', 'docs/m2_plateau_reduction_report.md')


def sha(b):
    return hashlib.sha256(b).hexdigest()


target_rel, section_path = sys.argv[1], sys.argv[2]
before_size, before_sha = int(sys.argv[3]), sys.argv[4]
section_size, section_sha = int(sys.argv[5]), sys.argv[6]
after_size = int(sys.argv[7])
if target_rel not in ALLOWED:
    sys.exit('REFUSED (nothing written): target not one of the two authorised files')
if not section_path.startswith(IN2):
    sys.exit('REFUSED (nothing written): section not in the pinned input folder')
target = REPO + target_rel
with open(target, 'rb') as fh:
    old = fh.read()
with open(section_path, 'rb') as fh:
    sec = fh.read()
problems = []
if len(old) != before_size:
    problems.append('before size %d != %d' % (len(old), before_size))
if sha(old) != before_sha:
    problems.append('before sha256 %s != %s' % (sha(old), before_sha))
if len(sec) != section_size:
    problems.append('section size %d != %d' % (len(sec), section_size))
if sha(sec) != section_sha:
    problems.append('section sha256 %s != %s' % (sha(sec), section_sha))
if before_size + section_size != after_size:
    problems.append('pinned sizes inconsistent')
if problems:
    sys.exit('REFUSED (nothing written): ' + '; '.join(problems))
print('before: %s %d bytes sha256 %s (as pinned)' % (target_rel, len(old), sha(old)))
print('section: %s %d bytes sha256 %s (as pinned)' % (section_path, len(sec), sha(sec)))
with open(target, 'ab', buffering=0) as fh:
    written = fh.write(sec)
print('append: one write call in append mode, %d bytes written' % written)
with open(target, 'rb') as fh:
    new = fh.read()
ok = (len(new) == after_size and sha(new[:before_size]) == before_sha and sha(new[before_size:]) == section_sha
      and written == section_size)
print('after: %d bytes; prefix(%d) sha256 %s; suffix sha256 %s' % (
    len(new), before_size, sha(new[:before_size]), sha(new[before_size:])))
print('after: new file sha256 %s' % sha(new))
print('RESULT: %s' % ('PASS' if ok else 'FAIL'))
