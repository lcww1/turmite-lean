"""List every number, time and digest of the report's fourth version outside sections 5 and 6, with the file it
comes from (text processing only; python3 -I; starts no process).

Usage: python3 -I claims_v4.py TEXT OUTPUT
A copy of claims_v3.py for the fourth version: the fourth version's check outputs are named, and the hand attribution
for "the Phase 5 staging" is keyed by a piece that stays on one line in the rewrapped paragraph of 9(d). claims_v3.py
was: as claims_v2.py, with the hand attributions (MANUAL) extended to the passages that the third version changes
(sections 1, 9 and 10), the session's addendum 2 and its review of the second version among the searched files.
For each line of sections 0-4 and 7-10:
  - a verbatim block ("Verbatim from [TAG]:" and its fenced block) is one claim, confirmed by the quotation check;
  - a table row made by the assembler (the six new files, the inventory) is one claim; a 7.5 row is one claim;
  - a tag [M2:...] or [C:...] is a claim on a line number, confirmed by the quotation check;
  - a reference path.lean:n is a declaration line, confirmed by the subagent's displays;
  - "line n" / "lines n-m" in section 4 are lines of the module, confirmed by the subagent's display;
  - numbers in headings are the text's own structure; numbers inside a formula (next to =, ≤, +, −, %, ★, ρ, .2,
    .1, or in the cell (0, 0)) are notation of the statements; a token d.d is a section reference of this text;
  - every other time, date, version, digest or number is searched, as written and without thousands separators, in
    the source files below; a number of at most two digits, or a word such as 1b, is attributed by hand (MANUAL: the
    first entry whose token is equal and whose context piece occurs in the line or in the line with its neighbours)
    or flagged NEEDS MANUAL.
"""

import hashlib
import os
import re
import sys

A = '/private/tmp/claude-501/s/287161708042/scratchpad/lrs'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad'
SOURCES = [
    ('steps_log.txt', A + '/steps_log.txt'),
    ('clock.txt', A + '/clock.txt'),
    ('conduct.txt', A + '/conduct.txt'),
    ('failures.txt', A + '/failures.txt'),
    ('session_figures.txt', SP + '/lrs_inputs_phase4/session_figures.txt'),
    ('session_figures_addendum_1.txt', SP + '/lrs_inputs_phase5/session_figures_addendum_1.txt'),
    ('session_figures_addendum_2.txt', SP + '/lrs_inputs_phase6/session_figures_addendum_2.txt'),
    ('session_review_of_main_text_v1.txt', SP + '/lrs_inputs_phase5/session_review_of_main_text_v1.txt'),
    ('session_review_of_main_text_v2.txt', SP + '/lrs_inputs_phase6/session_review_of_main_text_v2.txt'),
    ('brief_lrs_phase4b.md', SP + '/lrs_inputs_phase4b/brief_lrs_phase4b.md'),
    ('controls/results.txt', A + '/controls/results.txt'),
    ('record_table_parity.txt', A + '/record_table_parity.txt'),
    ('record_table_f2f3.txt', A + '/record_table_f2f3.txt'),
    ('record_table_trc.txt', A + '/record_table_trc.txt'),
    ('record_table_lrs.txt', A + '/record_table_lrs.txt'),
    ('build_TopRightCell.txt', A + '/build_TopRightCell.txt'),
    ('build_repository.txt', A + '/build_repository.txt'),
    ('inventory_out.txt', A + '/inventory_out.txt'),
    ('scan.txt', A + '/scan.txt'),
    ('driver_replacements.txt', A + '/driver_replacements.txt'),
    ('lrs_record kernel_identities', SP + '/lrs_record/focused_lower_row_separation/'
     'plateau_lower_row_separation_kernel_identities.txt'),
    ('commission_lrs.txt', SP + '/lrs_inputs_open/commission_lrs.txt'),
]
for _tag in ('parity', 'f2f3', 'trc', 'lrs'):
    for _part in ('start', 'exit'):
        SOURCES.append(('record_%s_%s.txt' % (_tag, _part), A + '/record_%s_%s.txt' % (_tag, _part)))
MODULE = 'TopRightCell.lean, displayed at 14:03:54 (clock.txt)'
SF = 'session_figures.txt'
AD = 'session_figures_addendum_1.txt'
AD2 = 'session_figures_addendum_2.txt'
NOTATION = 'notation: label difference 1 (the statements)'
MANUAL = [
    ('0', '(0 : Int)', 'notation: the type of hrow at module line 145 (' + MODULE + ')'),
    ('5', 'end with Phase 5', 'phase number (this text: the counts end with the Phase 5 figures, ' + AD2 + ' H\'\')'),
    ('5', 'in Phase 5 one message', 'phase number (conduct.txt B6)'),
    ('5', 'the Phase 5 staging', 'phase number (failures.txt, the Phase 5 entry written after the staging)'),
    ('5', 'Phase 5, 56', 'phase number (' + AD2 + ' H\'\')'),
    ('56', 'Phase 5, 56', AD2 + ' (H\'\': 56 tool calls)'),
    ('17', 'Bash 17', AD2 + ' (H\'\': Bash 17)'),
    ('25', 'Edit 25', AD2 + ' (H\'\': Edit 25)'),
    ('9', 'Read 9', AD2 + ' (H\'\': Read 9)'),
    ('4', 'Write 4', AD2 + ' (H\'\': Write 4)'),
    ('1', 'Write 4, the hand-back 1)', AD2 + ' (H\'\': the hand-back 1)'),
    ('76', 'Phase 4b, 76', AD + ' (H\': Phase 4b, 76 tool calls)'),
    ('13', 'Phase 4, 13 tool', AD + ' (H\': Phase 4, 13 tool calls); brief_lrs_phase4b.md section 1'),
    ('4', 'and 4; Lean examples', 'section number of this text'),
    ('4', 'Section 4:', 'commission section number (commission_lrs.txt)'),
    ('4', 'from the Phase 4 stop on', 'phase number (' + AD + ' M; ' + AD2 + ' M\')'),
    ('17', 'HEAD with 17 status entries', SF + ' (A2: 17 status entries, all untracked)'),
    ('53', 'The commission (53 lines', SF + ' (A1: 53 lines)'),
    ('62', '(62 lines: a 9-line', SF + ' (A4: 62 lines)'),
    ('9', 'a 9-line', SF + ' (A4: a 9-line header)'),
    ('1', 'with label difference 1 and every side s', NOTATION),
    ('1', 'side with label difference 1', NOTATION),
    ('141', 'Line 141 turns', MODULE),
    ('106', '106–109', MODULE),
    ('109', '106–109', MODULE),
    ('145', 'Line 145 reads', MODULE),
    ('0', '(`lake env lean`, 12:03:38–12:03:41) exited 0', 'steps_log.txt (step 2, dev compile attempt 1: exit 0)'),
    ('0', '(12:04:16–12:04:18) exited 0', 'steps_log.txt (step 2, lake build of the module: exit 0)'),
    ('0', '(12:04:37–12:04:39) exited 0', 'steps_log.txt (step 2, final explicit compile: exit 0)'),
    ('0', 'at 12:04:52) exited 0', 'steps_log.txt (step 2, repository build: exit 0); build_repository.txt'),
    ('35', 'Build completed successfully (35 jobs)', 'build_repository.txt; steps_log.txt (35 jobs)'),
    ('35', 'default build reports 35', 'build_repository.txt; steps_log.txt (35 jobs)'),
    ('50', '(50', SF + ' (B1: 50 lines); steps_log.txt (targets_fixed.lean, 50 lines)'),
    ('0', '11:48:48–11:48:51, exit 0', SF + ' (B1: exit 0)'),
    ('0', '12:17:14–12:17:18, exit 0', SF + ' (C1: exit 0)'),
    ('43', '2,879 bytes, 43 lines', 'steps_log.txt (phase 2 step 1: 43 lines); ' + SF + ' (C3: 43 lines)'),
    ('0', '12:08:12–12:08:15 with exit 0', 'steps_log.txt (step 3, conform.lean: exit 0)'),
    ('32', 'by 32 exact textual', 'steps_log.txt (phase 2: table written, 32 replacements); driver_replacements.txt'),
    ('0', 'lines) exited 0 with', 'record_lrs_exit.txt; steps_log.txt (phase 3 step 10: exit 0)'),
    ('5', 'end 5 14 843', 'lrs_record kernel_identities (trailer end 5 14 843); steps_log.txt (phase 2 step 3)'),
    ('14', 'end 5 14 843', 'lrs_record kernel_identities (trailer end 5 14 843); steps_log.txt (phase 2 step 3)'),
    ('33', '33 controls', 'controls/results.txt (SUMMARY: 33 controls)'),
    ('21', '(21 checker runs', 'controls/results.txt (21 rows whose command runs check_outputs.py check)'),
    ('9', '9 scans', 'controls/results.txt (9 rows whose command runs check_outputs.py scan)'),
    ('3', '3 refused shell runs', 'controls/results.txt (3 rows running the shell driver: C15, C16, C19)'),
    ('61', 'wanted in 61', SF + ' (E2)'),
    ('62', 'of 62 cases', SF + ' (E2)'),
    ('0', 'exit 0 for the scan', SF + ' (E3: both exit 0)'),
    ('1', 'after Phase 1, unchanged since', 'phase number (' + SF + ' D1: after Phase 1)'),
    ('0', 'every exit 0', SF + ' (D1: every exit code 0)'),
    ('5', 'module of 5 constants', SF + ' (D2: 5 constants)'),
    ('1b', 'worked on Phase 1b', 'phase number (' + SF + ' D1; ' + AD + ' L, P)'),
    ('0', 'no errors`, exit 0', SF + ' (D3: exit 0)'),
    ('0', 'valid fixture exit 0', SF + ' (D4: valid fixture exit 0)'),
    ('1', 'forbidden-axiom one 1', SF + ' (D4: forbidden-axiom fixture exit 1)'),
    ('5', 'are the same 5', SF + ' (D5: 5 each)'),
    ('1', "subagent's Phase 1", 'phase number (' + SF + ' D5: your own Phase 1 inventory)'),
    ('2', 'its Phase 2 brief', 'phase number (' + SF + ' D5: the Phase 2 brief)'),
    ('1', 'tree, run 1', 'run number (' + SF + ' F4: run 1)'),
    ('2', 'runs 2 to 4', 'run numbers (' + SF + ' F4: runs 2 to 4)'),
    ('4', 'runs 2 to 4', 'run numbers (' + SF + ' F4: runs 2 to 4)'),
    ('1', 'Section 1 of the commission', 'commission section number (commission_lrs.txt)'),
    ('2', 'Section 2 is derived', 'commission section number (commission_lrs.txt)'),
    ('3', 'Section 3: section 6', 'commission section number (commission_lrs.txt)'),
    ('0', '(step 0)', 'step number of section 5 (this text)'),
    ('1', 'commands of Phase 1 wrote', 'phase number (conduct.txt B1)'),
    ('1b', 'in\nPhase 1b the', 'phase number (conduct.txt B2, B3)'),
    ('1b', 'in Phase 1b the', 'phase number (conduct.txt B2, B3)'),
    ('4b', 'in Phase 4b one message', 'phase number (conduct.txt B4)'),
    ('4', 'In Phase 4 the harness', 'phase number (conduct.txt R1)'),
    ('4b', "Phase 4b the subagent's context", 'phase number (conduct.txt C1)'),
    ('13', 'typed "13:5x"', 'conduct.txt (N6: the typed label "13:5x")'),
    ('5x', 'typed "13:5x"', 'conduct.txt (N6: the typed label "13:5x")'),
    ('1b', '(Phase 1b, exit 1)', 'phase number (failures.txt, Phase 1b)'),
    ('1', '(Phase 1b, exit 1)', 'failures.txt (the draft 1 quote check exited 1)'),
    ('2', '(Phase 2)', 'phase number (failures.txt, Phase 2)'),
    ('1', 'Phases 1 to 3', 'phase numbers 1 and 3, and the count 1: conduct.txt (Phase 1b counts, B3; the other '
                           'phases 0)'),
    ('3', 'Phases 1 to 3', 'phase number (conduct.txt Phase 3 counts)'),
    ('6', 'relative form, 6', 'conduct.txt (B1: two log lines; Phase 3 counts: 4 commands)'),
    ('3', 'of Phase 3, stated', 'phase number (conduct.txt Phase 3 counts)'),
    ('0', '`cd`, 0', 'conduct.txt (Phases 1, 1b, 2 and 3 counts: second cd 0)'),
    ('4', 'audits: Phase 4, 13', 'phase number (' + AD + ' H\')'),
    ('4b', 'Phase 4b, 76', 'phase number (' + AD + ' H\')'),
    ('28', 'Bash 28, Edit 28', AD + ' (H\': Bash 28, Edit 28)'),
    ('11', '11, Write 8', AD + ' (H\': Read 11)'),
    ('8', '11, Write 8', AD + ' (H\': Write 8)'),
    ('1', 'the hand-back 1)', AD + ' (H\': the hand-back 1)'),
    ('4', 'as sections 4 to 6', 'section numbers of this text'),
    ('6', 'as sections 4 to 6', 'section numbers of this text'),
]
HEAD = re.compile(r'^## (\d+)\. ')
VERBATIM = re.compile(r'^Verbatim from \[(M2|C):([^\]]+)\]:$')
TAG = re.compile(r'\[(?:M2|C):[^\]]+\]')
PATHLINE = re.compile(r'[A-Za-z0-9_/.]+\.lean:\d+(?:[–-]\d+)?')
LINEREF = re.compile(r'\blines? (\d+)(?:[–-](\d+))?')
TOKEN = re.compile(r'\b\d{2}:\d{2}:\d{2}\b'
                   r'|\b\d{4}-\d{2}-\d{2}\b'
                   r'|\bv?\d+\.\d+\.\d+\b|darwin\d+\.\d+\.\d+'
                   r'|\b[0-9a-f]{64}\b|\b[0-9a-f]{40}\b|\b(?=[0-9a-f]*\d)(?=[0-9a-f]*[a-f])[0-9a-f]{8}\b'
                   r'|(?<![\w.])\d{1,3}(?:,\d{3})+(?!\w)'
                   r'|\b\d+[a-z]\b'
                   r'|(?<![\w])\d+(?:\.\d+)?(?![\w])')
SECTION_BEFORE = re.compile(r'\bsections?\s+(?:\d+\s+(?:and|to)\s+)?$')
NOTATION_NEAR = re.compile(r'[=≤≥<>+−%★]|ρ|\.2|\.1')
CELL = re.compile(r'\(0, ?0\)')


def kind_of(tok):
    if re.fullmatch(r'\d{2}:\d{2}:\d{2}', tok):
        return 'time'
    if re.fullmatch(r'\d{4}-\d{2}-\d{2}', tok):
        return 'date'
    if re.fullmatch(r'v?\d+\.\d+\.\d+|darwin\d+\.\d+\.\d+', tok):
        return 'version'
    if re.fullmatch(r'[0-9a-f]{40}|[0-9a-f]{64}', tok) or (len(tok) == 8 and re.search('[a-f]', tok)):
        return 'digest'
    return 'number'


def manual(tok, window):
    for t, piece, src in MANUAL:
        if t == tok and piece in window:
            return src
    return None


EXTRA = [('202', 'lines 202 to 228', AD + ' (C4\': FirstContact.lean:202-228)'),
         ('228', 'lines 202 to 228', AD + ' (C4\': FirstContact.lean:202-228)')]
# Order of the decisions for a token (the dry run of 15:51:21 showed why): a hand attribution whose piece stands in
# the line itself; then section reference and notation; then a hand attribution whose piece stands only in the
# neighbouring lines; then the search.


def main():
    if len(sys.argv) != 3:
        print('usage: claims_v4.py TEXT OUTPUT', file=sys.stderr)
        return 2
    if os.path.exists(sys.argv[2]):
        print('refusing to overwrite ' + sys.argv[2], file=sys.stderr)
        return 1
    raw = open(sys.argv[1], 'rb').read()
    lines = raw.decode('utf-8').split('\n')
    texts = [(label, open(path, encoding='utf-8', errors='replace').read()) for label, path in SOURCES]
    out = ['claims_v4.txt - every number, time and digest of the report text outside sections 5 and 6, with the file '
           'it comes from',
           'text: %s (sha256 %s); generated by %s/claims_v4.py' % (sys.argv[1], hashlib.sha256(raw).hexdigest(), A),
           'columns: text line | kind | token | context | source']
    section, in_fence = 0, False
    counts = {}
    unresolved = []

    def add(n, kind, tok, ctx, src):
        out.append('%d | %s | %s | %s | %s' % (n, kind, tok, ctx, src))
        counts[kind] = counts.get(kind, 0) + 1

    for n, line in enumerate(lines, 1):
        m = HEAD.match(line)
        if m and not in_fence:
            section = int(m.group(1))
        if section in (5, 6):
            continue
        v = VERBATIM.match(line)
        if v:
            add(n, 'block', 'verbatim block', v.group(1) + ':' + v.group(2), 'every figure of the block: the tagged '
                'file, line for line (quote_check_main_text_v4_out.txt: VERBATIM OK)')
            continue
        if line.startswith('```'):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        if line.startswith('#'):
            for tm in TOKEN.finditer(line):
                around = line[max(0, tm.start() - 3):tm.start()] + ' ' + line[tm.end():tm.end() + 3]
                if re.search(r'[=≤≥<>+−%★]|ρ', around):
                    add(n, 'notation', tm.group(0), line, 'the commission\'s title (commission_lrs.txt line 1)')
                else:
                    add(n, 'heading', tm.group(0), line, 'the structure of this text')
            continue
        if line.startswith('|') and not line.startswith('|---') and not line.startswith('| script') \
                and not line.startswith('| path') and not line.startswith('| index'):
            cells = [c.strip() for c in line.strip('|').split('|')]
            if cells[0].startswith('`TurmiteLean/') or (cells[0].startswith('`scripts/') and len(cells) == 4):
                add(n, 'table', 'six-file row', cells[0], 'lines, bytes and sha256 computed by '
                    'assemble_main_text_v1.py from the repository file (assemble_main_text_v4_out.txt); the same '
                    'digests in steps_log.txt')
                continue
            if re.fullmatch(r'\d', cells[0]):
                add(n, 'table', 'inventory row ' + cells[0], cells[3], 'made by assemble_main_text_v1.py from '
                    'lrs_record/focused_lower_row_separation/plateau_lower_row_separation_kernel_declarations.txt '
                    'and _kernel_axiom_audit.txt')
                continue
            if cells[0].startswith('`scripts/') and len(cells) == 5:
                add(n, 'table', '7.5 row', cells[0] + ' ' + cells[1] + ' exit ' + cells[2] + ' lines ' + cells[4],
                    'record_*_start.txt and record_*_exit.txt of the run; steps_log.txt (phase 3 steps 2, 6, 8: '
                    'start, exit, lines, last line); ' + SF + ' F3, F5')
                continue
        window = '\n'.join(lines[max(0, n - 2):n + 1])
        rest = line
        for t in TAG.findall(line):
            add(n, 'tag', t, 'quotation tag', 'quote_check_main_text_v4_out.txt (OK)')
        rest = TAG.sub(' ', rest)
        for p in PATHLINE.findall(rest):
            add(n, 'declaration line', p, 'first line of a declaration', 'the subagent\'s displays (clock '
                'readings 13:42:54 and 14:03:54)')
        rest = PATHLINE.sub(' ', rest)
        if section == 4:
            for lr in LINEREF.finditer(rest):
                add(n, 'module line', lr.group(0), rest[max(0, lr.start() - 25):lr.end() + 15].strip(), MODULE)
            rest = LINEREF.sub(' ', rest)
        for tm in TOKEN.finditer(rest):
            tok = tm.group(0)
            k = kind_of(tok)
            ctx = rest[max(0, tm.start() - 30):tm.end() + 25].replace('|', '/').strip()
            src = next((s for t, p, s in EXTRA + MANUAL if t == tok and p in line), None)
            if src:
                add(n, k, tok, ctx, src)
                continue
            if k == 'number':
                before = rest[:tm.start()]
                near = rest[max(0, tm.start() - 3):tm.end() + 3]
                if re.fullmatch(r'\d\.\d', tok) or SECTION_BEFORE.search(before):
                    add(n, 'section ref', tok, ctx, 'this text')
                    continue
                if NOTATION_NEAR.search(near) or CELL.search(rest[max(0, tm.start() - 4):tm.end() + 4]):
                    add(n, 'notation', tok, ctx, 'the statements (commission_lrs.txt; TopRightCell.lean)')
                    continue
            src = manual(tok, window)
            if src:
                add(n, k, tok, ctx, src)
                continue
            weak = k == 'number' and (len(tok.replace(',', '')) <= 2 or re.fullmatch(r'\d+[a-z]', tok))
            forms = {tok, tok.replace(',', '')}
            found = [label for label, text in texts if any(f in text for f in forms)]
            if weak:
                src = 'NEEDS MANUAL'
                unresolved.append((n, tok, ctx))
            elif found:
                src = ', '.join(found[:6]) + (' (+%d more)' % (len(found) - 6) if len(found) > 6 else '')
            else:
                src = 'NOT FOUND'
                unresolved.append((n, tok, ctx))
            add(n, k, tok, ctx, src)
    out.append('SUMMARY: ' + ', '.join('%s %d' % kv for kv in sorted(counts.items())) + '; unresolved %d'
               % len(unresolved))
    for n, tok, ctx in unresolved:
        out.append('UNRESOLVED: line %d: %s (%s)' % (n, tok, ctx))
    with open(sys.argv[2], 'x', encoding='utf-8') as h:
        h.write('\n'.join(out) + '\n')
    print(out[-1 - len(unresolved)])
    for n, tok, ctx in unresolved:
        print('UNRESOLVED: line %d: %s (%s)' % (n, tok, ctx))
    return 0


if __name__ == '__main__':
    sys.exit(main())
