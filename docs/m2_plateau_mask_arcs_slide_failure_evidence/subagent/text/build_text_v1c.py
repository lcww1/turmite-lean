# build_text_v1c.py -- assemble A/final/main_text_v1.md from main_text_v1_template_c.md, inserting by script:
#   @@SNAPSHOT@@   a table of the seven new files (path, bytes, sha256), computed from the files themselves;
#   @@STATEMENTS@@ the verbatim content of EV/focused/plateau_slide_failure_theorem_statements.txt;
#   @@F1@@         the declaration of the private helper companion_history_label, verbatim from MaskArcs.lean
#                  (from its `private theorem` line up to its `:= by`, the ` := by` removed);
#   @@INVENTORY@@  the 18 records of the run of record (index, kind, module, short name, dependencies), from
#                  EV/focused's declarations table and transcript;
#   @@INVLINE@@    the line beginning `Independent kernel inventory:` of A/verify_parity_run.txt (it must be line
#                  1166 and the only such line).
# Then it prints the word count (whitespace-separated tokens, as wc -w counts), the line count and the longest line
# outside fenced code blocks and tables. Reads only; writes only the output file under A. Starts no process.
import hashlib
import re

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/psf'
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
EVF = REPO + 'docs/m2_plateau_mask_arcs_slide_failure_evidence/focused/'
TEMPLATE = A + '/final_work/main_text_v1_template_c.md'
OUT = A + '/final/main_text_v1.md'
SEVEN = ['TurmiteLean/Highways/PlateauSlideFailure/MaskArcs.lean',
         'TurmiteLean/Highways/PlateauSlideFailure/SlideFailure.lean',
         'scripts/plateau_slide_failure/KernelAudit.lean',
         'scripts/plateau_slide_failure/TheoremStatements.lean',
         'scripts/plateau_slide_failure/check_outputs.py',
         'scripts/plateau_slide_failure/expected_theorem_statements.txt',
         'scripts/plateau_slide_failure/verify_plateau_slide_failure.sh']
NS = 'TurmiteLean.Highways.PlateauSlideFailure.'


def read(path):
    with open(path, 'rb') as handle:
        return handle.read()


def decode_ident(field):
    parts = field.split('/')[1:]
    return '.'.join(bytes.fromhex(p[2:]).decode('utf-8') if p.startswith('s:') else p[2:] for p in parts)


text = read(TEMPLATE).decode('utf-8')

rows = ['| file | bytes | sha256 |', '|---|---|---|']
for path in SEVEN:
    data = read(REPO + path)
    rows.append('| `%s` | %s | `%s` |' % (path, format(len(data), ','), hashlib.sha256(data).hexdigest()))
snapshot = '\n'.join(rows)

statements = read(EVF + 'plateau_slide_failure_theorem_statements.txt').decode('utf-8')
assert statements.endswith('\n')
statements = statements[:-1]

mask = read(REPO + SEVEN[0]).decode('utf-8').split('\n')
start = next(k for k, line in enumerate(mask) if line.startswith('private theorem companion_history_label'))
end = next(k for k in range(start, len(mask)) if mask[k].rstrip().endswith(':= by'))
f1_lines = mask[start:end + 1]
f1_lines[-1] = f1_lines[-1].rstrip()[:-len(':= by')].rstrip()
f1 = '\n'.join(f1_lines)

table = read(EVF + 'plateau_slide_failure_kernel_declarations.txt').decode('ascii').split('\n')[1:-2]
transcript = read(EVF + 'plateau_slide_failure_kernel_axiom_audit.txt').decode('utf-8').split('\n')[:-1]
assert len(table) == len(transcript) == 18, (len(table), len(transcript))
entries = []
for line, record in zip(table, transcript):
    tag, index, kind, module, name = line.split(' ')
    full = decode_ident(name)
    shown = record[1:record.index("' ")]
    assert full == shown, (full, shown)
    status = record[record.index("' ") + 2:]
    deps = status[len('depends on axioms: ['):-1] if status.startswith('depends on axioms: [') else 'none'
    m = re.fullmatch(r'_private\.TurmiteLean\.Highways\.PlateauSlideFailure\.(\w+)\.0\.' + re.escape(NS) + r'(.+)',
                     full)
    short = (m.group(2) + ' (private)') if m else full[len(NS):]
    assert m or full.startswith(NS), full
    entries.append((index, kind, decode_ident(module)[len(NS):], short, deps))
header = ('i', 'kind', 'module', 'name', 'dependencies')
widths = [max(len(e[c]) for e in entries + [header]) for c in range(5)]
lines = ['  '.join(header[c].ljust(widths[c]) for c in range(5)).rstrip()]
for e in entries:
    lines.append('  '.join(e[c].ljust(widths[c]) if c < 4 else e[c] for c in range(5)).rstrip())
inventory = '\n'.join(lines)

run = read(A + '/verify_parity_run.txt').decode('utf-8').split('\n')
hits = [(k + 1, line) for k, line in enumerate(run) if line.startswith('Independent kernel inventory:')]
assert len(hits) == 1 and hits[0][0] == 1166, hits
invline = hits[0][1]

for key, value in (('@@SNAPSHOT@@', snapshot), ('@@STATEMENTS@@', statements), ('@@F1@@', f1),
                   ('@@INVENTORY@@', inventory), ('@@INVLINE@@', invline)):
    assert text.count(key) == 1, key
    text = text.replace(key, value)
assert '@@' not in text
with open(OUT, 'w', encoding='utf-8') as handle:
    handle.write(text)

words = len(text.split())
all_lines = text.split('\n')
in_code = False
longest = (0, 0)
for number, line in enumerate(all_lines, 1):
    if line.startswith('```'):
        in_code = not in_code
        continue
    if in_code or line.startswith('|'):
        continue
    if len(line) > longest[0]:
        longest = (len(line), number)
print('written:', OUT)
print('words (whitespace tokens):', words)
print('lines:', len(all_lines) - (1 if text.endswith('\n') else 0))
print('longest line outside code blocks and tables: %d characters, line %d' % longest)
