"""make_candidate_v1.py -- builds A/guard/verify_plateau_slide_failure_candidate_v1.sh (exclusive create) from
  (1) the base driver, OPEN/base_driver/verify_plateau_slide_failure.sh (sha256 checked),
  (2) the reference verifier copy OPEN/verify_parity_b6363a65.sh (sha256 checked): its list `historical`, lines 163-202,
      spliced byte for byte at the @@HISTORICAL@@ placeholder,
  (3) A/guard/candidate_v1_parts.txt: header_a replaces base lines 8-11, header_b replaces base lines 13-15, guard
      replaces base lines 53-57; base line 58 becomes `if ! mkdir -- "$EVIDENCE"; then`; every other base line is kept.
Run with python3 -I. Reads only the three inputs; writes only the candidate; starts no process."""
import hashlib

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A, O = SP + '/gka', SP + '/gka_inputs_open'
BASE = O + '/base_driver/verify_plateau_slide_failure.sh'
REF = O + '/verify_parity_b6363a65.sh'
PARTS = A + '/guard/candidate_v1_parts.txt'
OUT = A + '/guard/verify_plateau_slide_failure_candidate_v1.sh'


def sha(b):
    return hashlib.sha256(b).hexdigest()


base_b, ref_b, parts_b = open(BASE, 'rb').read(), open(REF, 'rb').read(), open(PARTS, 'rb').read()
assert sha(base_b) == 'ff12019903c3978b43c563b3f50eafd6a8d60083483ddc4ecebdb6ca74563784', 'base driver changed'
assert sha(ref_b) == '7fcce75fa452b27ca40a75256920201281fd8f68442de3727b5f91418fc5b876', 'reference changed'
assert all(b < 0x80 for b in parts_b) and b'\t' not in parts_b, 'the parts file is not tab-free ASCII'
base = base_b.decode('utf-8').splitlines(keepends=True)
ref = ref_b.decode('utf-8').splitlines(keepends=True)
assert len(base) == 96 and len(ref) == 618

parts, cur = {}, None
for line in parts_b.decode('ascii').splitlines(keepends=True):
    if line.startswith('@@PART ') and line.endswith('@@\n'):
        cur = line[len('@@PART '):-3]
        parts[cur] = []
        continue
    if line == '@@END@@\n':
        cur = None
        continue
    assert cur is not None, f'a line outside any part: {line!r}'
    parts[cur].append(line)
assert set(parts) == {'header_a', 'header_b', 'guard'}, sorted(parts)
assert all(l.startswith('#') for l in parts['header_a'] + parts['header_b']), 'a header line is not a comment'

hist = ref[162:202]
assert hist[0].startswith("historical = ['docs/parity_certificate_evidence', ")
assert hist[-1].endswith("'docs/m2_plateau_first_single_pass_evidence']\n")
guard, spliced = [], 0
for line in parts['guard']:
    if line == '@@HISTORICAL@@\n':
        guard.extend(hist)
        spliced += 1
    else:
        guard.append(line)
assert spliced == 1

assert base[7].startswith('# The destination must not exist and its parent must be an existing directory.')
assert base[10] == '# fails stays as it is; a rerun needs a new destination.\n'
assert base[11] == '#\n'
assert base[12].startswith('# What it does, in this order: (i) refuses (status 2, a message on standard error')
assert base[14].startswith('# existing directory; (ii) creates the destination; (iii) checks that lean-toolchain')
assert base[15].startswith('# writes `lake env lean --version` to toolchain.txt')
assert base[52] == 'parent=$(dirname -- "$EVIDENCE")\n'
assert base[56] == 'fi\n'
assert base[57] == 'if ! mkdir "$EVIDENCE"; then\n'
assert base[58].startswith('  echo "verify_plateau_slide_failure: the destination exists already or cannot be created')

out = (base[0:7] + parts['header_a'] + base[11:12] + parts['header_b'] + base[15:52] + guard
       + ['if ! mkdir -- "$EVIDENCE"; then\n'] + base[58:])
text = ''.join(out).encode('utf-8')
with open(OUT, 'xb') as f:
    f.write(text)

lines = text.decode('utf-8').splitlines()
start = lines.index("  python3 -I - \"$1\" <<'GUARD'")
end = lines.index('GUARD')
print(f'candidate: {OUT}')
print(f'  lines {len(lines)}, bytes {len(text)}, sha256 {sha(text)}')
print(f'  header_a {len(parts["header_a"])} lines (replaces base 8-11), header_b {len(parts["header_b"])} lines '
      f'(replaces base 13-15), guard block {len(guard)} lines (replaces base 53-57; candidate lines '
      f'{len(base[0:7]) + len(parts["header_a"]) + 1 + len(parts["header_b"]) + len(base[15:52]) + 1}-'
      f'{len(base[0:7]) + len(parts["header_a"]) + 1 + len(parts["header_b"]) + len(base[15:52]) + len(guard)}), '
      f'mkdir line at candidate line {len(out) - len(base[58:])}')
print(f'  Python guard program: candidate lines {start + 2}-{end} ({end - start - 1} lines, the 40-line list included)')
print(f'  ASCII: {all(b < 0x80 for b in text)}; longest line {max(len(l) for l in lines)} characters; lines over 120: '
      f'{[i + 1 for i, l in enumerate(lines) if len(l) > 120]}')
print(f'  tail identity: candidate after its mkdir line == base lines 59-96: {out[len(out) - len(base[58:]):] == base[58:]}')
