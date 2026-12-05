"""Phase 5, step 3: the subagent's mechanical check of a written version of the report (text only; starts no process).

Usage: python3 -I mechanical_check.py TEXT PASSAGES
Checks: section 5 present exactly once, byte for byte; the words in all and outside section 5 (every word, and prose
only); the longest line outside section 5, code blocks and tables; code spans broken across lines; the nine
second-level headings; each fenced block against its source (the commission's lines 15-20, the run of record's
captured signature, Contact.lean lines 52-53, the inventory table's 24 rows against the run of record's files); and
every 64-digit digest of the text against the files it names (the six new files, the record) or a known figure.
"""
import hashlib
import re
import sys

text_path, passages_path = sys.argv[1:3]
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_record/focused_top_right_cell/'
COMMISSION = '/private/tmp/claude-501/s/287161708042/scratchpad/trf_inputs_open/commission_trf.txt'
CONTACT = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauFirstContact/Contact.lean'
R = '/Users/liamwelsh/Claude/turmite-lean/'
FILES = ['TurmiteLean/Highways/PlateauTopRightCell/FirstContact.lean', 'scripts/plateau_top_right_cell/KernelAudit.lean',
         'scripts/plateau_top_right_cell/TheoremStatements.lean', 'scripts/plateau_top_right_cell/check_outputs.py',
         'scripts/plateau_top_right_cell/expected_theorem_statements.txt',
         'scripts/plateau_top_right_cell/verify_plateau_top_right_cell.sh',
         'docs/m2_top_right_cell_first_contact_instruction_verbatim.md']
KNOWN = {'d1a25f270b56f988d84e54ae7ff584ecab3006e4': 'baseline commit (git rev-parse)',
         '0b4e7273aab33e7ae6c0e531bb8128e4a28eac67': 'its parent (git log %P)',
         'f2210aede5c23f2075064e7068d6e5f76d09dbcad8ae2a9011630948c5536e1d': 'the export (item D3)',
         'e08e7b782520fbecbaf250b525ee335464e01ce64eaddb84c60a616ba02fd48c': 'the private baseline list (item A3)'}

raw = open(text_path, 'rb').read()
text = raw.decode('utf-8')
s5_raw = open(passages_path, 'rb').read()
s5 = s5_raw.decode('utf-8')
print('text:', text_path)
print('lines (LF):', raw.count(b'\n'), '; bytes:', len(raw), '; sha256:', hashlib.sha256(raw).hexdigest())
print('section 5 (%s, sha256 %s) occurs %d time(s), byte for byte' % (passages_path.rsplit('/', 1)[1],
      hashlib.sha256(s5_raw).hexdigest()[:16] + '...', raw.count(s5_raw)))
start = text.index(s5)
outside = text[:start] + text[start + len(s5):]


def prose(t):
    res, code = [], False
    for ln in t.split('\n'):
        if ln.startswith('```'):
            code = not code
            continue
        if code or ln.startswith('|'):
            continue
        res.append(ln)
    return res


print('words in all:', len(text.split()), '; outside section 5:', len(outside.split()),
      '(prose only:', len(' '.join(prose(outside)).split()), ')')
print('longest line outside section 5, code blocks and tables:', max(len(x) for x in prose(outside)),
      '; lines over 118:', sum(1 for x in prose(outside) if len(x) > 118))
print('prose lines with an odd number of backticks:', sum(1 for x in prose(outside) if x.count('`') % 2))
heads = [x for x in text.split('\n') if x.startswith('## ')]
print('second-level headings:', len(heads), '; numbered 1 to 9 in order:',
      [h.split('.')[0] for h in heads] == ['## %d' % k for k in range(1, 10)])
print('fence lines inside section 5:', sum(1 for x in s5.split('\n') if x.startswith('```')))
blocks = re.findall(r'```[a-z]*\n(.*?)\n```', outside, re.S)
commission = '\n'.join(open(COMMISSION, encoding='utf-8').read().split('\n')[14:20])
statement = open(REC + 'plateau_top_right_cell_theorem_statements.txt', encoding='utf-8').read()[:-1]
singlepass = '\n'.join(open(CONTACT, encoding='utf-8').read().split('\n')[51:53])
print('fenced blocks:', len(blocks))
print('  block 1 equals commission lines 15-20:', blocks[0] == commission)
print('  block 2 equals the run of record\'s captured signature:', blocks[1] == statement)
print('  block 3 equals Contact.lean lines 52-53:', blocks[2] == singlepass)
rows = blocks[3].split('\n')[1:]
transcript = open(REC + 'plateau_top_right_cell_kernel_axiom_audit.txt', encoding='utf-8').read().split('\n')[:-1]
ok = len(rows) == len(transcript) == 24
for i, (row, line) in enumerate(zip(rows, transcript)):
    cells = row.split()
    name = line[1:line.index("'", 1)]
    short = cells[3]
    deps = line[line.index('[') + 1:-1] if '[' in line else ''
    ok = ok and cells[0] == str(i) and cells[1] == 'thm' and cells[2] == 'FirstContact' and name.endswith(short) \
        and row.rstrip().endswith(deps) and (('(private)' in row) == name.startswith('_private.'))
print('  block 4: 24 inventory rows consistent with the run of record\'s transcript:', ok)
digests = sorted(set(re.findall(r'\b[0-9a-f]{64}\b|\b[0-9a-f]{40}\b', outside)))
file_digest = {hashlib.sha256(open(R + f, 'rb').read()).hexdigest(): f for f in FILES}
print('distinct 40- or 64-digit hex strings outside section 5:', len(digests))
for d in digests:
    print('   %s  %s' % (d[:16] + '...', file_digest.get(d) or KNOWN.get(d) or 'UNKNOWN'))
