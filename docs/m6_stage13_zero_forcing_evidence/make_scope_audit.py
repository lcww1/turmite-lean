"""Assemble scope_audit.md (brief step 15 (i)) of the m6-stage13-zero-forcing milestone FROM the outputs of the step-5
and step-12 scripts (quoted, not retyped): evaluation_sites.txt, elaboration_diagnostics.txt and the per-declaration
diagnostics outputs in A/diag, scope_scan_output.txt, scope_scan_negative_controls.txt,
negative_controls_classification.txt, the control outputs in A/controls, rounds.txt, kernel_footprint.txt, and the
"files opened" lists that the checking scripts printed. Reads those files of the scratch directory only (printed at the
end of the generated file); writes only the scope audit.
Usage: python3 -I make_scope_audit.py <scratch dir> <out file>"""
import os, re, sys
A, outp = sys.argv[1], sys.argv[2]
OPENED = []
def rd(p):
    p = os.path.join(A, p)
    OPENED.append(p)
    return open(p, encoding='utf-8').read()
GROUP1 = ['lapIter', 'visitedIter', 'lapSymbols', 'lapVisited', 'visitCount', 'increment', 'itinerary', 'Exchanged',
          'AttachedAt', 'OnGamma', 'OnCompanion', 'GammaCell', 'CompanionCell', 'stageRecord', 'stageCertificate',
          'historyParity', 'countersIter', 'returnTime', 'blank', 'emptyVisited', 'stage13Candidate', 'originIter']
GROUP2 = ['stage13Change', 'stage13Alternative', 'C13', 'Z13', 'HC13', 'Cor13', 'pairChange', 'changedField', 'memInd',
          'changeMask', 'bothArcs', 'toggleOn', 'AllOddCornerFreeResidual', 'StageAnchorFree', 'AdmissibleChange',
          'columnChangeParity', 'rowChangeParity', 'columnChangeCount', 'rowChangeCount', 'positionCount']
def short(n):
    for pre in ('TurmiteLean.Parity.', 'TurmiteLean.'):
        if n.startswith(pre): return n[len(pre):]
    return n
def hit(n, ws):
    s = short(n)
    return [w for w in ws if s == w or s.startswith(w + '.')]
def sections(out):
    msgs, cur = [], None
    for line in out.split('\n'):
        if line.strip().endswith('[diag] Diagnostics'):
            msgs.append({}); cur = None; continue
        h = re.match(r'^\s*\[(\w+)\]\s+(.*?)\s*\(max: \d+, num: (\d+)\):?\s*$', line)
        if h and msgs:
            cur = h.group(1) + ' ' + h.group(2).strip(); msgs[-1].setdefault(cur, []); continue
        e = re.match(r'^\s*\[(\w+)\]\s+(\S+)\s*↦\s*(\d+)\s*$', line)
        if e and cur is not None:
            msgs[-1][cur].append(e.group(2))
    return msgs
L = ['# Scope audit — m6-stage13-zero-forcing (agent, Phase A)', '',
     'An evidence file, not the report. Every statement below is scoped to what a named script checked on named files;',
     'the quoted blocks are copied by make_scope_audit.py from the outputs named in their headings.', '']
ev = rd('evaluation_sites.txt')
L += ['## 1. What the two modules contain that is history-dependent (evaluation_sites.txt, Part 2)', '']
for part in re.findall(r'(== Part 2, .*?)(?=\n== |\nROLES)', ev, flags=re.S):
    L += ['```', part.rstrip(), '```', '']
L += ['## 2. Every `decide`, `rfl`, `unfold`, `show`, `simp` and `omega` site, with what it does (evaluation_sites.txt, Part 1)', '',
      'Part 1 lists every code line of the two modules with one of those words or a case split (`rcases`, `rintro`,',
      '`obtain`, `by_cases`, `cases`) or `set_option`; for each `decide` the decided closed proposition is extracted from',
      'its `(by decide : …)` text, for every other line the role from the script\'s ROLES table (each matched exactly once).', '']
for part in re.findall(r'(== Part 1, .*?)(?=\n== Part 2)', ev, flags=re.S):
    L += ['```', part.rstrip(), '```', '']
L += ['```', [l for l in ev.split('\n') if l.startswith('EVALUATION SITES')][0], '```', '']
ss = rd('scope_scan_output.txt')
neg = rd('scope_scan_negative_controls.txt')
L += ['## 3. The scope scan and its negative controls (scope_scan_output.txt, scope_scan_negative_controls.txt)', '',
      'The final run (07:56:33 GMT) with `--controls A/controls --companions A/controls/negative_controls_companions.lean`.',
      'Checks C1–C9 as described in the script\'s docstring. Its module part:', '']
mod_part = ss.split('== C5')[0]
L += ['```', mod_part.rstrip(), '```', '']
c8 = ss.split('== C8')[1].split('== C9')[0] if '== C8' in ss else ''
c9 = ss.split('== C9')[1].split('files opened')[0] if '== C9' in ss else ''
L += ['Controls (C8) and companions (C9):', '', '```', '== C8' + c8.rstrip(), '== C9' + c9.rstrip(), '```', '',
      'Verdict line: `%s`.' % [l for l in ss.split('\n') if l.startswith('SCOPE SCAN')][0], '',
      'The scan\'s own negative controls (six mutated TEXT copies, never compiled; each must make the scan exit 1):', '',
      '```', neg.rstrip(), '```', '']
L += ['## 4. The elaboration diagnostics (elaboration_diagnostics.txt; outputs A/diag/diag_<label>_output.txt)', '',
      'Each of the 67 new declarations compiled alone under `set_option diagnostics true in` and',
      '`set_option diagnostics.threshold 0 in`. Per declaration: the GROUP 1 names its output lists, with the section,',
      'and the GROUP 2 names, with the sections. "unfolded" sections are `[reduction] unfolded declarations`,',
      '`[reduction] unfolded reducible declarations`, `[reduction] unfolded instances` and `[kernel] unfolded',
      'declarations`; `[def_eq] heuristic for solving f a =?= f b` counts argument comparisons of two applications of the',
      'same function (a name listed there is compared, not unfolded).', '']
summ = rd('diag_run_summary.txt')
labs = [l.split()[0][len('diag_'):] for l in summ.split('\n') if l.strip()]
names = dict(re.findall(r'^\[(\S+)\] (\S+)  \(', rd('elaboration_diagnostics.txt'), flags=re.M))
for lab in labs:
    out = rd(os.path.join('diag', 'diag_%s_output.txt' % lab))
    msgs = sections(out)
    g1 = sorted({(w, c) for m in msgs for c, xs in m.items() for x in xs for w in hit(x, GROUP1)})
    g2 = {}
    for m in msgs:
        for c, xs in m.items():
            for x in xs:
                for w in hit(x, GROUP2):
                    g2.setdefault(w, set()).add(c)
    L.append('- [%s] %s — GROUP 1: %s; GROUP 2: %s' % (
        lab, names.get(lab, '?'), '; '.join('%s (%s)' % x for x in g1) or 'none listed',
        '; '.join('%s (%s)' % (w, ', '.join(sorted(cs))) for w, cs in sorted(g2.items())) or 'none listed'))
ed = rd('elaboration_diagnostics.txt')
L += ['', 'The table\'s own summary lines:', '', '```'] + [l for l in ed.split('\n') if l.startswith('declarations ')] + ['```', '']
L += ['Remark: the diagnostics of [S36] list `BlankResidualOccurrence` as unfolded (reduction and kernel): the `obtain`',
      'on the reviewed occurrence `blankResidualOccurrence_thirteen` opens that predicate to reach its first clause',
      '`13 % 2 = 1`; the predicate is in neither watched group, and no GROUP 1 name is listed for [S36].', '']
L += ['## 5. Every scratch `.lean` file and what the scan lists for it (scope_scan_output.txt, C5)', '',
      'The scan read every `.lean` file under A found by `find` with `A/replicas` pruned (the replicas are copies of the',
      'repository, not scratch sources). For each it prints the matches of `#eval`/`#reduce`/native/kernel `decide`, the six',
      'forbidden words (whole words), `#print axioms` lines, `decide` sites and the (E1)–(E2) identifier net. Compiled = it',
      'appears in A/rounds.txt.', '']
rounds = rd('rounds.txt')
c5 = ss.split('== C5')[1].split('== C8')[0]
for l in c5.split('\n'):
    m = re.match(r'^  (\S+\.lean): (.*)$', l)
    if m:
        f = m.group(1)
        base = os.path.basename(f)
        comp = ('compiled' if (base in rounds or f in rounds or 'diag/' in f and 'R10' in rounds or
                               re.match(r'controls/K\d+\.lean', f) and base != 'K08.lean')
                else 'NOT compiled')
        if f == 'controls/K08.lean':
            comp = 'NOT compiled (withheld)'
        SPECIAL = {'out/All.lean': 'not compiled in A; byte-identical to the placed TurmiteLean/Parity/All.lean, built by lake (R05)',
                   'out/Stage13ZeroForcing.lean': 'not compiled in A; byte-identical to the placed module, compiled in R05, R07, R13',
                   'out/PairChangeConstraints.lean': 'compiled (R04); byte-identical to the placed module',
                   'src/PairChangeConstraints.lean': 'not compiled itself; copied unchanged to out/ by gen_modules.py',
                   'check_names_a.lean': 'NOT compiled (written by the first pre-check run; the compiled list is check_names.lean)'}
        comp = SPECIAL.get(f, comp)
        if f.startswith('dryrun/TheoremStatements_dry'):
            comp = 'compiled (dry run of the statement listing)'
        L.append('- `%s` (%s): %s' % (f, comp, m.group(2)))
L += ['', '```', [l for l in c5.split('\n') if 'scanned' in l][0].strip(), '```', '',
      'In these %s files the scan found no `#eval`, `#reduce`, native or kernel `decide` and none of the six words; the'
      ' `decide` sites of the scratch files are copies of the module lines listed in section 2 (combined drafts, tail'
      ' probes, the module copies, the diagnostics drivers), the companions\' two `(by decide : (1 : Parity) ≠ 0)`, and'
      ' the deliberately failing `example : ¬ (0 : Nat) = 0 := by decide` of A/combined_r02.lean (a closed Nat'
      ' proposition).' % re.search(r'scanned: (\d+)', c5).group(1), '']
cls = rd('negative_controls_classification.txt')
L += ['## 6. The negative controls and their classification (negative_controls_classification.txt)', '', '```', cls.rstrip(), '```', '']
L += ['## 7. What the verification pipeline re-checked (§0 (E7))', '',
      '`scripts/verify_parity.sh` (one run, 07:46:55–07:49:45 GMT) rebuilt the library, compiled every one of the 232',
      'Parity modules, regenerated the statement listing of every Parity declaration and ran the kernel dependency audit',
      'of every TurmiteLean.Parity constant — it re-checked the existing proofs, among them the earlier milestones\' proofs',
      'about explicit stage tables. The dry run (07:41:53–07:42:07) did the same listing and audit into A. The root',
      '`scripts/verify.sh` on a fresh replica re-checked the root library. Nothing in these runs is a stage calculation',
      'of this milestone; this audit makes no claim about what the existing modules evaluate.', '']
L += ['## 8. Files each checking script opened (from the lists they printed)', '']
for f, title in (('evaluation_sites.txt', 'evaluation_sites.py'), ('scope_scan_output.txt', 'scope_scan.py (final run)'),
                 ('elab_diag_table_stdout.txt', 'elab_diag.py table'), ('elab_diag_gen_output.txt', 'elab_diag.py gen')):
    t = rd(f)
    m = re.search(r'files opened \((\d+)[^)]*\):\n((?:  .*\n?)*)', t)
    if m:
        lst = [x.strip() for x in m.group(2).split('\n') if x.strip()]
        rel = [os.path.relpath(x, A) if x.startswith(A) else x for x in lst]
        if len(rel) > 12:
            L.append('- %s: %s files — %s, … (the scratch .lean files listed in section 5), %s' %
                     (title, m.group(1), ', '.join(rel[:4]), ', '.join(rel[-2:])))
        else:
            L.append('- %s: %s files — %s' % (title, m.group(1), ', '.join(rel)))
L += ['- prechecks.py: the statements file, the two modules (several times, for the closure), the import lines of the',
      '  TurmiteLean sources in the closure (no *Replay* module opened; ReplayTraversal met by name), PREV/theorem_statements.txt',
      '  and 308 tracked Lean sources (git ls-files names minus the six replay modules, the two statement listings and the',
      '  new modules) — the full list is in prechecks_output.txt;',
      '- inclusion_check.py: PREV/theorem_statements.txt, PREV/kernel audit, the two new modules, the new evidence\'s',
      '  statement listing and audit (inclusion_check_output.txt);',
      '- scope_controls.py: the two modules; each of its six scan runs opened what scope_scan.py prints;',
      '- run_controls.py, make_conformance.py, inventory.py, edit_verifier.py, rehearse.py, gen_modules.py: as printed in',
      '  their outputs (kept in the evidence directory).', '']
clock = rd('clock.txt')
NOTE_PREFIXES = ('NOTE (launch', 'NOTE (thought', '07:27:40  step 5: Read OLD/evaluation_sites.py', 'DECISION (07:53',
                 'RULE BREACH (noticed')
notes = [l for l in clock.split('\n') if l.startswith(NOTE_PREFIXES)]
L += ['## 9. Thoughts and steps at or beyond the boundary that the agent logged (A/clock.txt)', '']
L += ['- ' + n for n in notes]
L += ['', 'files read by make_scope_audit.py (%d): %s' % (len(OPENED), ', '.join(os.path.relpath(p, A) for p in OPENED))]
open(outp, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
print('written', outp, len(L), 'lines')
