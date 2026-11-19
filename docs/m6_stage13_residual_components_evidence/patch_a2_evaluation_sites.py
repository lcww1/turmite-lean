"""Correction round A2: exact replacements in A/evaluation_sites.py (annotation texts only; no pattern, check or
listing logic changes). Each old text must occur exactly once. Prints the file it opened and wrote.
Usage: python3 -I patch_a2_evaluation_sites.py <evaluation_sites.py>"""
import sys

p = sys.argv[1]
t = open(p, encoding='utf-8').read()
print('opened:', p)
PAIRS = [
    (r'''LOOK = ('its type contains the two lookahead conjuncts of StageAnchorFree (about lapSymbols of the stage-13 field), '
        'unreduced')''',
     r'''LOOK = ('its type contains the two lookahead conjuncts of StageAnchorFree (¬ GammaCell and ¬ CompanionCell of lapSymbols '
        'of the field); the names the elaborator unfolds for the theorem: elaboration_diagnostics.txt')'''),
    (r'''     'cell, unreduced (no conjunct inspected)'),''',
     r'''     'cell (no conjunct is projected)'),'''),
    (r'''     'used; the value of hK q.cell q.side hpq has the lookahead conjuncts in its type, unreduced; no .2.2'),''',
     r'''     'used; the type of hK q.cell q.side hpq holds the lookahead conjuncts; no .2.2 (the elaborator\'s reduction list '
     'for this theorem holds StageAnchorFree ↦ 4 and GammaCell ↦ 1 and no lapSymbols, CompanionCell or OnCompanion: '
     'elaboration_diagnostics.txt)'),'''),
    (r'''     'lookahead conjuncts, unreduced)'),''',
     r'''     'lookahead conjuncts; the elaborator\'s lists for this theorem hold StageAnchorFree and no lapSymbols: '
     'elaboration_diagnostics.txt)'),'''),
    (r'''     'every x, u (the stage-14 field; AttachedAt names Exchanged, unreduced)'),''',
     r'''     'every x, u (the stage-14 field; the definition of AttachedAt names Exchanged)'),'''),
    (r'''     'count 1), hex : Exchanged blankStage14 x (not unfolded), the third conjunct (¬ OnGamma) bound as _'),''',
     r'''     'count 1), hex : Exchanged blankStage14 x, the third conjunct (¬ OnGamma) bound as _; no tactic of the proof is '
     '`unfold`, but the elaborator\'s reduction list for this theorem holds Exchanged ↦ 2 (elaboration_diagnostics.txt)'),'''),
    (r'''     'criterion exchanged_iff (Lap.lean:153): (count 1 and odd stage-14 symbol) or count 2; no symbol after lap 14 is formed'),''',
     r'''     'criterion exchanged_iff (Lap.lean:153): (count 1 and odd stage-14 symbol) or count 2. No text of the module forms '
     'the symbol after lap 14; in elaborating this theorem Lean unfolds the definition Exchanged (Exchanged ↦ 2), whose '
     'body (Lap.lean:92) names rotorOf (lapSymbols blankStage14 x) at the variable cell x; its lists for this theorem '
     'hold no lapSymbols, increment, visitCount or rotorOf, and the kernel\'s list holds no Exchanged '
     '(elaboration_diagnostics.txt)'),'''),
]
for old, new in PAIRS:
    assert t.count(old) == 1, (t.count(old), old[:80])
    t = t.replace(old, new)
open(p, 'w', encoding='utf-8').write(t)
print('replaced %d texts; wrote: %s' % (len(PAIRS), p))
