"""Negative controls of scope_scan.py (m6-stage13-residual-components); each must exit 1. Reads the three placed modules,
a printed-statements file and two Lean-level control files (all printed); writes only scratch TEXT copies (under a new
directory given) and prints the record. No Lean is run; the mutated copies are scanned as TEXT, are never compiled,
elaborated or passed to lake or lean, and are kept under names that do not end in `.lean` (modules as <name>.lean.txt,
controls as <name>.lean.txt, the printed statements as a .txt). Adapted by this milestone's agent from the m6-stage11
agent's scope_controls.py, with the eight controls of the sealed note (N3), NC8 as amended (A1):
  NC1: Stage13Lookahead with the stage index of [S30] lapIter_fourteen_blank replaced by a numeral >= 15 (assembled at run
       time, so that this script's source names no stage beyond 14);
  NC2: Stage13ResidualTarget with the text `lapSymbols blankStage13` inserted into a proof line (the proof of [S14]);
  NC3: the printed statements with `stage13Candidate` replaced by `axisEdge` in the printed [S41];
  NC4: Stage13ResidualTarget with a `.2.2` projection inserted into the proof of [S28];
  NC5: Stage13Lookahead with the proof of [S44] no longer naming blankResidualOccurrence_lower_bound_thirteen;
  NC6: the control K03 with its stage numeral (after lapIter) replaced by a numeral >= 15 (assembled at run time);
  NC7: the control K01 with the numeral after BlankResidualOccurrence replaced by 11 (the return-index shift checked as
       TEXT only);
  NC8: Stage13Lookahead with the text `lapSymbols blankStage14` inserted into a proof line (the proof of [S35]).
Usage: python3 -I scope_controls.py <statements_s13.md> <modules dir> <theorem_statements.txt> <conformance output>
       <control dir> <scan script> <new scratch dir>"""
import os, re, shutil, subprocess, sys
stmd, mdir, stmts, conf, cdir, scan, nd = sys.argv[1:8]
assert not os.path.lexists(nd), nd
os.makedirs(nd)
MODS = ['BlankStage1213', 'Stage13ResidualTarget', 'Stage13Lookahead']
opened = []
def rd(p):
    opened.append(p)
    return open(p, encoding='utf-8').read()
SRC = {m: rd(os.path.join(mdir, m + '.lean')) for m in MODS}
HI = str(10 + 5)
def module_copy(tag, changes):
    d = os.path.join(nd, tag)
    os.makedirs(d)
    for m in MODS:
        t = SRC[m]
        if m in changes:
            old, new = changes[m]
            assert t.count(old) == 1, (tag, m, old)
            t = t.replace(old, new)
        open(os.path.join(d, m + '.lean.txt'), 'w', encoding='utf-8').write(t)
    return d
def run(tag, args, expect_rule):
    r = subprocess.run(['python3', '-I', scan, stmd] + args, capture_output=True, text=True)
    out = r.stdout + r.stderr
    open(os.path.join(nd, tag + '_scan_output.txt'), 'w', encoding='utf-8').write(out)
    probs = [l for l in out.split('\n') if l.startswith('PROBLEM')]
    good = r.returncode == 1 and any(expect_rule in l for l in probs)
    print('%s %-4s exit %d; PROBLEM lines: %d; the expected rule %s reported: %s'
          % ('ok  ' if good else 'FAIL', tag, r.returncode, len(probs), expect_rule, any(expect_rule in l for l in probs)))
    for l in probs:
        print('      ' + l[:200])
    return good
results = []
# NC1
d = module_copy('NC1', {'Stage13Lookahead': ('theorem lapIter_fourteen_blank : lapIter 14 blank = blankStage14',
                                             'theorem lapIter_fourteen_blank : lapIter ' + HI + ' blank = blankStage14')})
results.append(run('NC1', [d], '(b3)'))
# NC2
d = module_copy('NC2', {'Stage13ResidualTarget': ('  rw [lapIter_thirteen_blank, gammaCell_iff, visitCount_blankStage13 x]\n',
                                                  '  rw [lapIter_thirteen_blank, gammaCell_iff, visitCount_blankStage13 x]\n'
                                                  '  have _hNC2 := lapSymbols blankStage13\n')})
results.append(run('NC2', [d], '(b2)'))
# NC3
t = rd(stmts)
key = '\nTurmiteLean.Parity.blankResidualOccurrence_thirteen : '
assert t.count(key) == 1
start = t.index(key) + 1
m = re.compile(r'\n@?TurmiteLean\.Parity\.').search(t, start + 1)
end = m.start() if m else len(t)
blk = t[start:end]
assert blk.count('stage13Candidate') == 1, blk
nc3 = os.path.join(nd, 'NC3_theorem_statements.txt')
open(nc3, 'w', encoding='utf-8').write(t[:start] + blk.replace('stage13Candidate', 'axisEdge') + t[end:])
results.append(run('NC3', [mdir, nc3, conf], '(c) printed: [S41]'))
# NC4
d = module_copy('NC4', {'Stage13ResidualTarget': ('    · exact absurd h1 (hK q.cell q.side hpq).2.1\n',
                                                  '    · exact absurd h1 (hK q.cell q.side hpq).2.2.1\n')})
results.append(run('NC4', [d], '(b2)'))
# NC5
d = module_copy('NC5', {'Stage13Lookahead': ('  ⟨exists_blankResidualOccurrence_thirteen, blankResidualOccurrence_lower_bound_thirteen⟩\n',
                                             '  ⟨exists_blankResidualOccurrence_thirteen, fun r p h => other_bound r p h⟩\n')})
results.append(run('NC5', [d], '(e) the proof of [S44]'))
# NC6
k03 = rd(os.path.join(cdir, 'K03.lean'))
assert k03.count('lapIter 12 blank') == 1
nc6 = os.path.join(nd, 'NC6_K03.lean.txt')
open(nc6, 'w', encoding='utf-8').write(k03.replace('lapIter 12 blank', 'lapIter ' + HI + ' blank'))
results.append(run('NC6', [mdir, '--negative', nc6], '(f) the control file NC6_K03.lean.txt'))
# NC7
k01 = rd(os.path.join(cdir, 'K01.lean'))
assert k01.count('BlankResidualOccurrence 13 axisEdge') == 1
nc7 = os.path.join(nd, 'NC7_K01.lean.txt')
open(nc7, 'w', encoding='utf-8').write(k01.replace('BlankResidualOccurrence 13 axisEdge', 'BlankResidualOccurrence 11 axisEdge'))
results.append(run('NC7', [mdir, '--negative', nc7], '(f) the control file NC7_K01.lean.txt'))
# NC8
d = module_copy('NC8', {'Stage13Lookahead': ('  rw [lapIter_fourteen_blank] at h\n',
                                             '  rw [lapIter_fourteen_blank] at h\n  have _hNC8 := lapSymbols blankStage14\n')})
results.append(run('NC8', [d], '(b3)'))
print('files opened:')
for p in opened:
    print('  ' + p)
print('scope-scan negative controls: %d of %d exited 1 with the expected rule' % (sum(results), len(results)))
sys.exit(0 if all(results) and len(results) == 8 else 1)
