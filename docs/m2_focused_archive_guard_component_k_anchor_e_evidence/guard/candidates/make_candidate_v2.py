"""make_candidate_v2.py -- builds A/guard/verify_plateau_slide_failure_candidate_v2.sh (exclusive create) from candidate
v1 (A/guard/verify_plateau_slide_failure_candidate_v1.sh, sha256 checked) and A/guard/candidate_v2_parts.txt
(brief_gka_phase1b.md section 2, G3b). Changes, by v1 line numbers:
  26-30  the `archive` class text            -> archive_text
  38-42  the `lookup` class text             -> lookup_text
  45-59  the order / reference / limits text -> order_text
  after 244 (the end of the docs lookup)     -> g3b (the archive identities of docs/, before the walk)
  256-265 v1's reserved lookups for R1       -> deleted
  266    the walk's comment                  -> walk_comment
  before 281                                 -> identity_check (the archive identities, anywhere on the chain)
  282-285 v1's R1 loop                       -> deleted
  290-294 v1's reserved_failed refusal       -> deleted
Every other v1 line is kept byte for byte. Run with python3 -I; reads the two inputs, writes only the candidate,
starts no process."""
import hashlib

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
A = SP + '/gka'
V1 = A + '/guard/verify_plateau_slide_failure_candidate_v1.sh'
PARTS = A + '/guard/candidate_v2_parts.txt'
OUT = A + '/guard/verify_plateau_slide_failure_candidate_v2.sh'


def sha(b):
    return hashlib.sha256(b).hexdigest()


v1_b, parts_b = open(V1, 'rb').read(), open(PARTS, 'rb').read()
assert sha(v1_b) == '31719df16464898a0e09f848b407a33f2e117854695b442d43d1d7ac4d7d3a24', 'v1 changed'
assert all(b < 0x80 for b in parts_b) and b'\t' not in parts_b, 'the parts file is not tab-free ASCII'
v = v1_b.decode('utf-8').splitlines(keepends=True)
assert len(v) == 451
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
assert set(parts) == {'archive_text', 'lookup_text', 'order_text', 'g3b', 'walk_comment', 'identity_check'}
assert all(l.startswith('#') for k in ('archive_text', 'lookup_text', 'order_text') for l in parts[k])

# the v1 lines replaced or deleted (1-based numbers in the comments)
assert v[25].startswith('#   archive       the destination lies beneath the repository')          # 26
assert v[29].startswith('#                 or has a name that ends in _evidence, ignoring case;')   # 30
assert v[37].startswith('#   lookup        a lookup or resolution that one of these decisions')     # 38
assert v[41].startswith('#                 reserved name in the name equivalence refuses only')     # 42
assert v[44].startswith('# Walking up the chain, each directory is checked')                        # 45
assert v[58] == '# destination, never a child of the old one.\n'                                    # 59
assert v[243] == '            docs, docs_identity = resolved_docs, identity(item[1])\n'             # 244
assert v[244].startswith('    # The chain from the resolved parent up to /')                         # 245
assert v[254] == '                break\n'                                                          # 255
assert v[255].startswith('    # The reserved directories that exist (links followed')                # 256
assert v[264] == '                reserved_failed.append((name, item[1]))\n'                         # 265
assert v[265].startswith('    # Walk up: the directory\'s own lookup, then toolchain.txt (marker), then, strictly')  # 266
assert v[266].startswith('    for index, (directory, item) in enumerate(zip(chain, items)):')        # 267
assert v[279].startswith("                             f'whether {directory!r}, on the resolved chain of {where}")  # 280
assert v[280] == '        if at is not None and index < at:\n'                                       # 281
assert v[281] == '            for name, reserved_identity in reserved:\n'                            # 282
assert v[284].startswith("                                      f'the reserved archive {name}; archives are")  # 285
assert v[285] == "            if os.path.basename(directory).casefold().endswith('_evidence'):\n"    # 286
assert v[288] == "                                  'for byte')\n"                                   # 289
assert v[289] == '            if reserved_failed:\n'                                                 # 290
assert v[293].startswith("                                 f'{where}, is the same directory')")      # 294
assert v[294] == '    if at is None:\n'                                                              # 295

out = (v[0:25] + parts['archive_text'] + v[30:37] + parts['lookup_text'] + v[42:44] + parts['order_text']
       + v[59:244] + parts['g3b'] + v[244:255] + parts['walk_comment'] + v[266:280] + parts['identity_check']
       + [v[280]] + v[285:289] + v[294:])
text = ''.join(out).encode('utf-8')
with open(OUT, 'xb') as f:
    f.write(text)
lines = text.decode('utf-8').splitlines()
new = set()
for k in parts:
    new.update(l.rstrip('\n') for l in parts[k])
print(f'candidate v2: {OUT}')
print(f'  lines {len(lines)}, bytes {len(text)}, sha256 {sha(text)}')
print(f'  parts: ' + ', '.join(f'{k} {len(parts[k])}' for k in ('archive_text', 'lookup_text', 'order_text', 'g3b',
                                                              'walk_comment', 'identity_check')))
print(f'  ASCII: {all(b < 0x80 for b in text)}; new lines over 120 characters: '
      f'{[i + 1 for i, l in enumerate(lines) if len(l) > 120 and l in new]}')
start = lines.index("  python3 -I - \"$1\" <<'GUARD'")
end = lines.index('GUARD')
print(f'  Python guard program: v2 lines {start + 2}-{end} ({end - start - 1} lines)')
tail_v1 = v[294:]
print(f'  v1 lines 295-451 kept at the end: {out[len(out) - len(tail_v1):] == tail_v1}; v1 lines 60-244 kept: '
      f'{out[len(v[0:25]) + 7 + 7 + 7 + 2 + 19:][:185] == v[59:244]}')
