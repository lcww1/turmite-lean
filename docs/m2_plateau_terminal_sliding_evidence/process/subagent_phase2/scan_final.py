# scan_final.py (generated from scan.py: ShiftedData annotation lines + 1 after the step-0a docstring edit; output scan_final.txt) — source scans of the four new modules (run with python3 -I); writes A/scan.txt.
# (1) the words of D3's last sentence, as whole words, and set_option; substring hits of 'axiom' and 'admit' shown;
# (2) every numeral (concrete) index of lapIter / visitedIter / historyParity, and of visitCount / stageRecord through
#     them; (3) every decide / rfl / simp / omega / norm_num call, with its line and what it proves (the annotation
#     table below is the author's reading of each call, checked here for completeness line by line);
# (4) the goals that `rw` closes by its automatic `rfl`.
import re

A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/pts'
D = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauTerminalSliding/'
MODS = ['ShiftedData', 'Witnesses', 'Slide', 'Terminal']

ANN = {
    ('ShiftedData', 127): ['omega: k ≤ τ (from k + 2 ≤ τ; argument of field_shadow_upto)',
                           'omega: k < τ (from k + 2 ≤ τ; argument of zero_below)'],
    ('ShiftedData', 128): ['omega: k + 1 < τ (from k + 2 ≤ τ; argument of mask_zero_lap)'],
    ('ShiftedData', 169): ['omega: k ≤ τ (argument of field_shadow_upto)',
                           'omega: k ≤ τ + 1 (argument of visited_shadow_upto)'],
    ('ShiftedData', 171): ['omega: k < τ (argument of zero_below)'],
    ('ShiftedData', 172): ['omega: k + 1 < τ (argument of mask_zero_lap)'],
    ('ShiftedData', 184): ['omega: k ≤ τ (from k + 2 ≤ τ; argument of shifted_data_iff_record)'],
    ('ShiftedData', 196): ['omega: k + 1 < τ (argument of zero_below at the offset k + 1)'],
    ('ShiftedData', 198): ['omega: k < τ (argument of zero_below)'],
    ('ShiftedData', 249): ['omega: k < τ (argument of zero_below)'],
    ('ShiftedData', 251): ['omega: k + 1 < τ (argument of mask_zero_lap)'],
    ('Witnesses', 65): ['decide: ∀ a : Parity, a = 1 ↔ ¬ a + 1 = 1 (a two-case table over Fin 2, after revert)'],
    ('Witnesses', 99): ['omega: τ - 1 < τ (from 3 ≤ τ; argument of zero_below)'],
    ('Witnesses', 102): ['omega: τ - 2 < τ (from 3 ≤ τ; argument of zero_below)'],
    ('Witnesses', 105): ['omega: i + τ = i + (τ - 1) + 1 (from 3 ≤ τ; index rewrite)'],
    ('Witnesses', 127): ['omega: i + (τ - 2) + 1 = i + (τ - 1) (from 3 ≤ τ; index rewrite)'],
    ('Witnesses', 129): ['omega: τ - 2 + 2 ≤ τ (from 3 ≤ τ; argument of shifted_pi_ne)'],
    ('Witnesses', 140): ['omega: i + (τ - 2) + 1 = i + (τ - 1) (from 3 ≤ τ; index rewrite)'],
    ('Witnesses', 168): ['omega: i + (τ - 1) + 1 = i + τ (from 3 ≤ τ; index rewrite)'],
    ('Witnesses', 169): ['omega: j + (τ - 1) + 1 = j + τ (from 3 ≤ τ; index rewrite)'],
    ('Witnesses', 234): ['omega: k = τ - 2 ∨ k = τ - 1 ∨ k = τ ∨ k = τ + 1 (from τ - 2 ≤ k ≤ τ + 1, 3 ≤ τ)'],
    ('Witnesses', 255): ['omega: k = τ - 2 ∨ k = τ - 1 ∨ k = τ (from τ - 2 ≤ k ≤ τ, 3 ≤ τ)'],
    ('Slide', 63): ['omega: τ - 1 = 2 (from 3 ≤ τ < 4; rewrite of the offset in w8)'],
    ('Slide', 64): ['omega: ¬ 4 ≤ τ (from τ < 4)'],
    ('Slide', 65): ['omega: 2 + 2 ≤ τ (from 4 ≤ τ; argument of shifted_data_iff)'],
    ('Slide', 66): ['omega: i + 2 + 1 = i + 3 (index rewrite in p3)'],
    ('Slide', 79): ['omega: τ - 2 = 2 (from 4 ≤ τ < 5; rewrite of the offset in w7)'],
    ('Slide', 111): ['omega: k + (τ - k) = τ (from k ≤ τ; offset rewrite)'],
    ('Slide', 114): ['omega: k + m < τ (from m < τ - k and k ≤ τ; argument of the minimality clause)'],
    ('Slide', 122): ['omega: 2 ≤ τ (from 3 ≤ τ; argument of firstSinglePass_shift)'],
    ('Slide', 137): ['omega: (i + 2) % 2 = 1 (from i % 2 = 1)', 'omega: (j + 2) % 2 = 1 (from j % 2 = 1)',
                     'omega: i + 2 < j + 2 (from i < j)', 'omega: 2 ≤ τ + 1 (argument of labelDifference_shift)'],
    ('Slide', 138): ['omega: 2 ≤ τ + 1 (argument of returnMask_shift)'],
    ('Terminal', 71): ['omega: τ = 3 (from 3 ≤ τ < 4)'],
    ('Terminal', 74): ['omega: i + (τ - 1) = i + 2 (from 3 ≤ τ < 4; index rewrite in hc)'],
    ('Terminal', 106): ['omega: ¬ 3 ≤ τ (from τ ≤ 0; the base case of the bound induction is vacuous)'],
    ('Terminal', 115): ['omega: τ - 2 ≤ N (from τ ≤ N + 1 and 5 ≤ τ; argument of the induction hypothesis)'],
    ('Terminal', 116): ['omega: n + 1 ≤ (τ - 3) / 2 (from n ≤ (τ - 2 - 3) / 2 and 5 ≤ τ; the terminal bound)'],
    ('Terminal', 120): ['omega: i + 2 * r = i (from r = 0)'],
    ('Terminal', 121): ['omega: j + 2 * r = j (from r = 0)'],
    ('Terminal', 123): ['rfl: labelDifference i j = labelDifference i j (the first link)',
                        'rfl: returnMask i j = returnMask i j (the first link)',
                        'omega: τ + 2 * r = τ (from r = 0)'],
    ('Terminal', 125): ['omega: r - 1 ≤ n (from r ≤ n + 1)'],
    ('Terminal', 126): ['omega: i + 2 * r = i + 2 + 2 * (r - 1) (from 0 < r)'],
    ('Terminal', 127): ['omega: j + 2 * r = j + 2 + 2 * (r - 1) (from 0 < r)'],
    ('Terminal', 129): ['omega: τr + 2 * r = τ (from τr + 2 * (r - 1) = τ - 2, 0 < r, 5 ≤ τ)'],
    ('Terminal', 130): ['omega: r - 1 < n (from r < n + 1 and 0 < r)'],
    ('Terminal', 132): ['omega: i + 2 * (n + 1) + 2 = i + 2 + 2 * n + 2'],
    ('Terminal', 133): ['omega: j + 2 * (n + 1) + 2 = j + 2 + 2 * n + 2'],
    ('Terminal', 136): ['omega: i + 2 * (n + 1) = i + 2 + 2 * n'],
    ('Terminal', 137): ['omega: j + 2 * (n + 1) = j + 2 + 2 * n'],
    ('Terminal', 139): ['omega: τs + 2 * (n + 1) = τ (from τs + 2 * n = τ - 2 and 5 ≤ τ)'],
    ('Terminal', 146): ['omega: i + 2 * r = i (from r ≤ 0)'],
    ('Terminal', 147): ['omega: j + 2 * r = j (from r ≤ 0)'],
    ('Terminal', 149): ['rfl: labelDifference i j = labelDifference i j (the only link)',
                        'rfl: returnMask i j = returnMask i j (the only link)',
                        'omega: τ + 2 * r = τ (from r ≤ 0)', 'omega: ¬ r < 0'],
    ('Terminal', 150): ['omega: i + 2 * 0 + 2 = i + 2'],
    ('Terminal', 151): ['omega: j + 2 * 0 + 2 = j + 2'],
    ('Terminal', 154): ['omega: i + 2 * 0 = i'],
    ('Terminal', 155): ['omega: j + 2 * 0 = j'],
    ('Terminal', 157): ['omega: τ + 2 * 0 = τ'],
}

FORBID = ['sorry', 'admit', 'axiom', 'native_decide', 'unsafe', 'implemented_by']
TACT = re.compile(r'\b(decide|rfl|simp|simp_all|omega|norm_num|native_decide|aesop)\b')
NUMIDX = [re.compile(r'\b(lapIter|visitedIter)\s+\(?\s*\d'),
          re.compile(r'\bhistoryParity\s+\S+\s+\S+\s+\(?\s*\d')]

rep = []
problems = 0
seen = set()
calls = 0
for mod in MODS:
    L = open(D + mod + '.lean', encoding='utf-8').read().split('\n')
    rep.append('== %s (%d lines)' % (mod, len(L)))
    for w in FORBID:
        hits = [(n, l) for n, l in enumerate(L, 1) if re.search(r'\b' + w + r'\b', l)]
        rep.append('  whole word %-15s: %d' % (w, len(hits)))
        for n, l in hits:
            rep.append('    line %d: %s' % (n, l.strip()))
        problems += len(hits)
    for w in ['#eval', '#reduce', 'set_option']:
        hits = [(n, l) for n, l in enumerate(L, 1) if w in l]
        rep.append('  substring %-16s: %d' % (w, len(hits)))
        problems += len(hits)
    for w in ['axiom', 'admit']:
        hits = [(n, l) for n, l in enumerate(L, 1) if w in l]
        other = [(n, l) for n, l in hits if not l.startswith('#print axioms ')]
        rep.append('  substring %-16s: %d lines, of which %d are `#print axioms` commands; other lines: %s' %
                   (w, len(hits), len(hits) - len(other), [n for n, _ in other]))
        problems += len(other)
    num = [(n, l) for n, l in enumerate(L, 1) if any(p.search(l) for p in NUMIDX)]
    rep.append('  numeral index of lapIter / visitedIter / historyParity: %d %s' % (len(num), [n for n, _ in num]))
    problems += len(num)
    rep.append('  decide / rfl / simp / omega / norm_num calls:')
    for n, l in enumerate(L, 1):
        found = TACT.findall(l)
        if not found:
            continue
        ann = ANN.get((mod, n))
        if ann is None or len(ann) != len(found) or any(not a.startswith(f + ':') for f, a in zip(found, ann)):
            rep.append('    line %d: UNANNOTATED or MISMATCHED: %s | %s' % (n, found, l.strip()))
            problems += 1
            continue
        seen.add((mod, n))
        for a in ann:
            calls += 1
            rep.append('    line %d: %s' % (n, a))
stale = [k for k in ANN if k not in seen]
rep.append('')
rep.append('calls listed: %d; annotation entries never matched: %s' % (calls, stale))
problems += len(stale)
rep.append('calls whose goal mentions a numeral index of lapIter, visitedIter, visitCount, historyParity or '
           'stageRecord: none (every goal above is an arithmetic statement about natural numbers or a parity '
           'table; no goal mentions those functions)')
rep.append('goals closed by the automatic rfl of rw (no explicit call): Slide returnMask_shift, '
           '`changeMask (labelDifference i j) = changeMask (labelDifference i j)`; Slide firstSinglePass_shift '
           '(reindex), the iff of two identical conjunctions `returnMask i j x ∧ visitCount (lapIter (i + (k + m)) '
           'Parity.blank) x = 1` (an offset added to the variable index i)')
rep.append('problems found: %d' % problems)
open(A + '/scan_final.txt', 'w', encoding='utf-8').write('\n'.join(rep) + '\n')
print('\n'.join(rep))
