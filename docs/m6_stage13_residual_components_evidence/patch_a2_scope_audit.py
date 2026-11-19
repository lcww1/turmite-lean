"""Correction round A2: exact replacements in A/make_scope_audit.py (texts of Sections 6, 7, 8, 11, 12 and the header;
two new inputs: elaboration_diagnostics.txt and list_names_diag_output.txt). Each old text must occur exactly once.
Prints the file it opened and wrote. Usage: python3 -I patch_a2_scope_audit.py <make_scope_audit.py>"""
import sys

p = sys.argv[1]
t = open(p, encoding='utf-8').read()
print('opened:', p)
PAIRS = [
    # docstring
    (r'''A/conf/neg_out/negative_controls_classification.txt; the scope-scan controls from A/scope_scan_negative_controls.txt.''',
     r'''A/conf/neg_out/negative_controls_classification.txt; the scope-scan controls from A/scope_scan_negative_controls.txt;
the elaboration diagnostics from A/elaboration_diagnostics.txt and the listing of the 44 diagnostics copies from
A/list_names_diag_output.txt (both added in correction round A2).'''),
    # inputs
    (r'''nc = rd('scope_scan_negative_controls.txt')
''',
     r'''nc = rd('scope_scan_negative_controls.txt')
ed = rd('elaboration_diagnostics.txt')
listed = ed[ed.index('Listed for'):ed.index('theorems with an error or warning line')].rstrip('\n')
lnD = rd('list_names_diag_output.txt')
'''),
    # header
    (r'''        'listings of my scratch Lean files (Section 8), the control classification (Section 10) and my logs (clock.txt,',
        'rounds.txt, failures_and_reruns.txt). Times are GMT, 2026-11-19, from `date -u` readings or file times.', '',''',
     r'''        'listings of my scratch Lean files (Section 8), the control classification (Section 10), the elaboration',
        'diagnostics of the 44 placed theorems (elaboration_diagnostics.txt; Sections 6 and 7; correction round A2) and my',
        'logs (clock.txt, rounds.txt, failures_and_reruns.txt). Times are GMT, 2026-11-19, from `date -u` readings or file',
        'times.', '','''),
    # Section 6, lookahead terms
    (r'''        '- Unreduced lookahead terms in a type (Part 2 of Section 5): the statements and hypotheses of [S25] and [S28] (a',
        '  hypothesis of type `AllOddCornerFreeResidual`, destructured; in [S28] its `StageAnchorFree` component is used only',
        '  through `.2.1`, the second conjunct, at a nearby half-edge; no `.2.2` anywhere in Stage13ResidualTarget.lean), and',
        '  [S39]-[S44] in Stage13Lookahead.lean, where the two lookahead conjuncts are proved by [S37] and [S38].',''',
     r'''        '- Lookahead terms in a type (Part 2 of Section 5): the statements and hypotheses of [S25] and [S28] (a hypothesis',
        '  of type `AllOddCornerFreeResidual`, destructured; in [S28] its `StageAnchorFree` component is used only through',
        '  `.2.1`, the second conjunct, at a nearby half-edge; no `.2.2` anywhere in Stage13ResidualTarget.lean), and',
        '  [S39]-[S44] in Stage13Lookahead.lean, where the two lookahead conjuncts are proved by [S37] and [S38]. The',
        '  elaborator\'s reduction lists (elaboration_diagnostics.txt) hold `StageAnchorFree` for [S25], [S28], [S39], [S40]',
        '  and `GammaCell` for [S27], [S28]; they hold `lapSymbols` and `increment` for [S1], [S6], [S29] only.','''),
    # Section 6, Exchanged
    (r'''        '  `blankEast` (a `decide` over the four cells (0, 0), (1, 0), (1, -1), (0, -1) of `parity (blankStage14 y) ≠ 1`); no',
        '  tactic unfolds `Exchanged` and no symbol after lap 14 is formed. `CompanionCell` (stage-14 field) is destructured',
        '  in [S36] down to its `AttachedAt`.', '',''',
     r'''        '  `blankEast` (a `decide` over the four cells (0, 0), (1, 0), (1, -1), (0, -1) of `parity (blankStage14 y) ≠ 1`). No',
        '  tactic of the modules is `unfold`, and no text of a new module forms a symbol after lap 14. In elaborating [S35],',
        '  however, Lean unfolds the definition `Exchanged` (Lap.lean:92): the reduction list for [S35] holds `Exchanged ↦ 2`',
        '  among its 21 names (with `AttachedAt ↦ 6`, `blankStage14 ↦ 4`, `parity ↦ 4`), and the body of `Exchanged` names',
        '  the symbol after lap 14 at the variable cell x, `rotorOf (lapSymbols blankStage14 x)`; the lists for [S35] hold no',
        '  `lapSymbols`, `increment`, `visitCount` or `rotorOf`, and the kernel\'s list for [S35] holds no `Exchanged`',
        '  (elaboration_diagnostics.txt; Section 7). `CompanionCell` (stage-14 field) is destructured in [S36] down to its',
        '  `AttachedAt`.', '','''),
    # Section 7, the elaboration item
    (r'''        '- Module: [S35] through `exchanged_iff`, at the cells of `blankEast` (from the visit count 1), as in Section 6.',''',
     r'''        '- Module: [S35] through `exchanged_iff`, at the cells of `blankEast` (from the visit count 1), as in Section 6.',
        '- Elaboration of [S35] (correction round A2; its verbatim copy A/diag/diag_S35.lean, compiled alone in the batch',
        '  22:57:10-22:57:32 GMT): the reduction list (21 names) holds `Exchanged ↦ 2`, `AttachedAt ↦ 6`, `blankStage14 ↦ 4`',
        '  and `parity ↦ 4`; the definition `Exchanged` (Lap.lean:92) is `rotorOf (lapSymbols σ x) ≠ rotorOf (σ x)`, here',
        '  with σ = `blankStage14` at the variable cell x; no `lapSymbols`, `increment`, `visitCount` or `rotorOf` is listed',
        '  for [S35], and the kernel\'s list (81 names) holds no `Exchanged`. The watched names, verbatim from',
        '  elaboration_diagnostics.txt:', '', '```', listed, '```','''),
    (r'''        '- Nowhere else.', '',''',
     r'''        '- Nowhere else in my files and logs; of the diagnostics I ran (the 44 copies of correction round A2, the 32',
        '  controls), only those of [S35] list `Exchanged`.', '','''),
    # Section 8, the diagnostics copies
    (r'''        'of the modules, Section 5):'] + summary(lnA) + [
        '', '## 9. Classes of file that a name scan of mine does not vouch for', '',''',
     r'''        'of the modules, Section 5):'] + summary(lnA) + [
        '', 'Correction round A2 (after my gate record): the 44 diagnostics copies A/diag/diag_S1.lean ... diag_S44.lean',
        '(elab_diag.py gen, 22:56:49 GMT; each holds the five header lines `import TurmiteLean.Parity.All`, the two',
        'diagnostics options, `namespace S13Diag` and `open TurmiteLean TurmiteLean.Parity Classical`, then ONE placed theorem',
        'verbatim -- a contiguous slice of its module, asserted by the script -- and `end S13Diag`), compiled alone',
        '22:57:10-22:57:32 GMT, each exit 0 with no error or warning line; outputs A/diag/diag_S<n>_output.txt; table',
        'elaboration_diagnostics.txt. Mechanical listing (list_names.py, 23:03:26, list_names_diag_output.txt):'] + summary(lnD) + [
        '', '## 9. Classes of file that a name scan of mine does not vouch for', '','''),
    # Section 11
    (r'''        '- This list covers the checking scripts kept as files; it does not cover my inline commands (python3 -I one-liners,',''',
     r'''        '- Correction round A2: elab_diag.py gen read the three placed modules; elab_diag.py table read the 44 diagnostics',
        '  sources and their 44 outputs in A/diag; list_names.py read the 44 sources; patch_a2_evaluation_sites.py and',
        '  patch_a2_scope_audit.py read and rewrote evaluation_sites.py and make_scope_audit.py (each prints its list).',
        '- This list covers the checking scripts kept as files; it does not cover my inline commands (python3 -I one-liners,','''),
    # Section 12
    (r'''        'No new module of this milestone forms a symbol, field, itinerary, visit count or visited set after lap 14: [S35]',
        'decides the exchange-site predicate of the stage-14 field through the reviewed `exchanged_iff` (Lap.lean:153), from the',
        'stage-14 visit counts and parities. In scratch the agent evaluated that criterion at the four cells of the stage-14',
        'period and nowhere else, and once, in thought, formed the symbol after lap 14 at those four cells. The prescribed',''',
     r'''        'No text of a new module forms a symbol, field, itinerary, visit count or visited set after lap 14: [S35] decides',
        'the exchange-site predicate of the stage-14 field through the reviewed `exchanged_iff` (Lap.lean:153), from the',
        'stage-14 visit counts and parities. In elaborating [S35] Lean unfolds the definition `Exchanged` (Lap.lean:92)',
        '(`Exchanged ↦ 2` in its reduction list), whose body names the symbol after lap 14 at the variable cell, unevaluated:',
        'no `lapSymbols`, `increment`, `visitCount` or `rotorOf` is listed for [S35]; `lapSymbols` and `increment` are',
        'listed for [S1], [S6], [S29] only, and the kernel\'s list for [S35] holds no `Exchanged`. In scratch the agent',
        'evaluated that criterion at the four cells of the stage-14 period and nowhere else, and once, in thought, formed',
        'the symbol after lap 14 at those four cells. The prescribed','''),
    (r'''        'list every existing module; what the existing modules evaluate was not inspected for this statement.', '',''',
     r'''        'list every existing module; what the existing modules evaluate was not inspected for this statement.', '',
        'Correction round A2: the first sentence above replaces "No new module of this milestone forms a symbol, field,',
        'itinerary, visit count or visited set after lap 14", which the elaboration diagnostics of [S35] show to be',
        'inexact (Section 7).', '','''),
]
for old, new in PAIRS:
    assert t.count(old) == 1, (t.count(old), old[:90])
    t = t.replace(old, new)
open(p, 'w', encoding='utf-8').write(t)
print('replaced %d texts; wrote: %s' % (len(PAIRS), p))
