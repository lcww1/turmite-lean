"""c1_static.py CANDIDATE -- the static controls C1 of brief_gka.md on one candidate version (python3 -I; reads the
candidate, the base driver copy and the reference copy; writes nothing; starts no process):
  C1.1 the candidate's reserved list equals the reference's `historical` (80 names, same order), both extracted by the
       same regular expression;
  C1.2 the diff against the base (difflib): every changed base line lies in 8-11, 13-15 (header comment) or 53-58 (the
       dirname / [ -d ] lines and the mkdir line), every inserted header line is a comment, and the head (base 1-7, 12,
       16-52) and the tail (base 59-96) are byte-identical;
  C1.3 (sh -n is run by the calling shell command);
  C1.4 none of os.path.lexists, os.path.exists, os.path.isdir, os.path.samefile; every realpath call carries
       strict=True; the Python program between the here-document markers compiles.
Prints one line per control with PASS/FAIL and exits 1 if any fails."""
import difflib, hashlib, re, sys

SP = ('/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/'
      'd6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad')
O = SP + '/gka_inputs_open'
cand_path = sys.argv[1]
cand = open(cand_path, 'rb').read().decode('utf-8')
base = open(O + '/base_driver/verify_plateau_slide_failure.sh', 'rb').read().decode('utf-8')
ref = open(O + '/verify_parity_b6363a65.sh', 'rb').read().decode('utf-8')
assert hashlib.sha256(base.encode()).hexdigest() == 'ff12019903c3978b43c563b3f50eafd6a8d60083483ddc4ecebdb6ca74563784'
assert hashlib.sha256(ref.encode()).hexdigest() == '7fcce75fa452b27ca40a75256920201281fd8f68442de3727b5f91418fc5b876'
ok = True


def report(label, passed, detail):
    global ok
    ok = ok and passed
    print(f'{label}: {"PASS" if passed else "FAIL"} -- {detail}')


def historical_of(text):
    blocks = re.findall(r"historical = \[(.*?)\]", text, re.S)
    assert len(blocks) == 1, f'{len(blocks)} historical blocks'
    return re.findall(r"'([^']+)'", blocks[0])


H_ref, H_cand = historical_of(ref), historical_of(cand)
report('C1.1 reserved list', H_ref == H_cand and len(H_ref) == 80 and len(set(H_ref)) == 80,
       f'reference {len(H_ref)} names ({len(set(H_ref))} distinct), candidate {len(H_cand)} names, equal in order: '
       f'{H_ref == H_cand}; docs/m6_collision_paper_scratch_archive in both: '
       f'{"docs/m6_collision_paper_scratch_archive" in H_ref and "docs/m6_collision_paper_scratch_archive" in H_cand}')

b, c = base.splitlines(keepends=True), cand.splitlines(keepends=True)
allowed = set(range(8, 12)) | set(range(13, 16)) | set(range(53, 59))
regions, bad = [], []
for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, b, c, autojunk=False).get_opcodes():
    if tag == 'equal':
        continue
    removed = list(range(i1 + 1, i2 + 1))
    regions.append(f'{tag} base {i1 + 1}-{i2} -> candidate {j1 + 1}-{j2} ({i2 - i1} removed, {j2 - j1} inserted)')
    if any(n not in allowed for n in removed):
        bad.append(f'base lines {removed} outside the allowed ranges')
    if i1 < 15 and not all(l.startswith('#') for l in c[j1:j2]):
        bad.append(f'a non-comment line inserted in the header region (candidate {j1 + 1}-{j2})')
    # r2 (failures.txt F1): an insertion is allowed anywhere inside the replaced block base 53-58 (0-based 52..58),
    # because difflib may align lines such as "  exit 2" and "fi" of the base with identical lines of the new guard.
    if tag == 'insert' and i1 >= 15 and not 52 <= i1 <= 58:
        bad.append(f'an insertion at base position {i1} outside the guard')
    if tag != 'insert' and i1 >= 15 and not (52 <= i1 and i2 <= 58):
        bad.append(f'a change of base {i1 + 1}-{i2} outside the guard block 53-58')
head_same = b[0:7] == c[0:7]
tail_same = c[-len(b[58:]):] == b[58:]
report('C1.2 diff against the base', not bad and head_same and tail_same,
       f'{len(regions)} changed regions: ' + '; '.join(regions) + f'; base 1-7 identical: {head_same}; base 59-96 '
       f'identical at the end: {tail_same}' + (f'; PROBLEMS: {bad}' if bad else ''))
removed_total = sum(i2 - i1 for t, i1, i2, j1, j2 in difflib.SequenceMatcher(None, b, c, autojunk=False).get_opcodes() if t != 'equal')
inserted_total = sum(j2 - j1 for t, i1, i2, j1, j2 in difflib.SequenceMatcher(None, b, c, autojunk=False).get_opcodes() if t != 'equal')
print(f'C1.2 numbers: base {len(b)} lines, candidate {len(c)} lines; {removed_total} base lines replaced by '
      f'{inserted_total} candidate lines')

forbidden = ['os.path.lexists', 'os.path.exists', 'os.path.isdir', 'os.path.samefile']
hits = {f: cand.count(f) for f in forbidden}
calls = [m.start() for m in re.finditer(r'realpath\(', cand)]
nonstrict = []
for pos in calls:
    depth, k = 0, pos + len('realpath')
    while True:
        ch = cand[k]
        depth += ch == '('
        depth -= ch == ')'
        k += 1
        if depth == 0:
            break
    call = cand[pos:k]
    if 'strict=True' not in call:
        nonstrict.append(call)
start = cand.index("<<'GUARD'\n") + len("<<'GUARD'\n")
end = cand.index('\nGUARD\n', start)
program = cand[start:end + 1]
try:
    compile(program, '<guard>', 'exec')
    compiled = 'compiles'
except SyntaxError as error:
    compiled = f'SyntaxError {error}'
report('C1.4 forbidden predicates and realpath', not any(hits.values()) and not nonstrict and compiled == 'compiles',
       f'occurrences {hits}; realpath calls {len(calls)}, without strict=True {len(nonstrict)} {nonstrict}; '
       f'the Python program ({program.count(chr(10))} lines) {compiled}')
print('C1 (script part): ' + ('ALL PASS' if ok else 'FAILED'))
sys.exit(0 if ok else 1)
