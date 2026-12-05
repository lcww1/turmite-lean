#!/usr/bin/env python3
"""Orchestrator (the top-right footprint cell and first contact): cite check of the replacement passages.
usage: python3 -I passages_cite_check_trf.py <passages file>
Every quotation of the passages is looked up, after collapsing white space (and removing the block-quote marks of the
text), in its named source — line 66 or line 75 of the reviewed note as it stands in the repository, or the session's
frozen copy of the commission — and in the passages: it must be found exactly once in each. Then the two note lines
are RECONSTRUCTED from the quoted pieces (replaced clauses and retained parts) and compared with the note, so that
nothing on either line is left unaccounted for. Also: lines, words, the longest line. Reads only."""
import re, sys
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
SP = '/private/tmp/claude-501/s/287161708042/scratchpad/'
norm = lambda s: re.sub(r'\s+', ' ', re.sub(r'(?m)^> ?', '', s)).strip()
raw = open(sys.argv[1], encoding='utf-8').read()
text = norm(raw)
note = open(REPO + 'docs/m2_rho_ge_four_audit_corrections_note.md', encoding='utf-8').read().split('\n')
src = {'note line 66': norm(note[65]), 'note line 75': norm(note[74]),
       'commission': norm(open(SP + 'review_trf/commission_trf_source_copy.txt', encoding='utf-8').read())}
Q = [
 ('note line 66', "(i) M6's earlier-even, one-visit extremal cell in M, its support arc located by this audit in the base tiling (link 5) and separated by the correction note from every contact cell"),
 ('commission', "M6 identified the earlier-even, one-visit extremal cell in the mask. The audit located the south–west support arc of c★ in the common base tiling. The correction note showed on paper that the cell c★ differs from every first-contact cell y. Whether their incident support arcs can lie on the same base curve remains open."),
 ('note line 66', "Neither concerns the record or a rule domain at u or v; (i) concerns the base tiling, where it supplies a support curve."),
 ('note line 75', "(Lean states only K12's one-visit part, existentially)"),
 ('note line 75', "no declaration states c★'s facts together"),
 ('commission', "Under equal endpoint poses and rotor fields, extremal_single_visit gives a single existential witness satisfying all three conclusions together. The cell has one departure in the interval, its earlier symbol is even, and its later symbol is its earlier symbol plus one. The baseline theorem statement leaves the witness unnamed. Its proof traces the choice to the top-right footprint cell. returns_even_cell_raised exports the increment and earlier evenness."),
 ('note line 75', "line 59, A.4 (c) and ctx₀'s validity are not re-derived; the support arc's location is the audit's paper deduction, and K12 and C3 are M6's"),
 ('note line 75', "a curve period's existence is read only through its use"),
 ('note line 75', "c★ = x, and whether x is a contact cell at ρ = 4 and at even ρ ≥ 6, stay OPEN; the gap of §4."),
 ('commission', "Attribute kernel status to the new cell inequality once verified."),
 ('note line 66', "`(i) the chronological orientation of 3–4`"),
 ('note line 66', "`Neither concerns the record, the tiling or a rule domain at u or v.`"),
 ('note line 66', 'to "(link 5)"'),
 ('note line 75', "Unresolved premises:"),
]
ok = 0
for i, (s, q) in enumerate(Q, 1):
    a, b = src[s].count(q), text.count(q)
    good = a == 1 and b == 1
    ok += good
    print('%2d. %s: in source %d | in the text %d | %s | %s%s' % (i, s, a, b, 'OK' if good else '** LOOK **', q[:60], '...' if len(q) > 60 else ''))
print('quotations checked: %d | found once in the named source and once in the text: %d' % (len(Q), ok))
CITE = '[M2:docs/m2_rho_ge_four_reachability_anchor_audit.md:65]'
q = [x[1] for x in Q]
l66 = '- Line 65, for ' + q[10] + CITE + ' ' + q[12] + ': "' + q[0] + '"; for ' + q[11] + CITE + ': "' + q[2] + '"'
l75 = '- ' + q[13] + ' ' + q[6] + ' ' + q[3] + '; ' + q[7] + '; ' + q[4] + '; ' + q[8]
print('note line 66 rebuilt from the quoted pieces and the two citations of the audit\'s line 65: %s' % (l66 == src['note line 66']))
print('note line 75 rebuilt from the quoted pieces: %s' % (l75 == src['note line 75']))
lines = raw.split('\n')
print('passages: %d lines, %d bytes, %d words, longest line %d | note: %d lines' % (
    raw.count('\n'), len(raw.encode()), len(raw.split()), max(len(l) for l in lines), len(note) - 1))
