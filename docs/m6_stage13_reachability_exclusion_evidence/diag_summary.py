"""Summary of the elaboration diagnostics by SECTION KIND (brief step 5(b)). Reads only the table written by
elab_diag.py (argument 1) and writes the summary (argument 2). For every name of the brief's watched list and for the
other definitions that the diagnostics show unfolded, it lists, per declaration, the section and the counter, keeping
apart the sections that record an UNFOLDING (elaborator `reduction unfolded declarations` / `reduction unfolded
reducible declarations`, kernel `kernel unfolded declarations`) from the `def_eq heuristic for solving f a =?= f b`
section (the unifier's same-head heuristic, which compares the arguments of two applications of the same constant
instead of unfolding it) and from `type_class used instances`. Exit 0 iff the only watched STRICT names in an
UNFOLDING section are the three literal lists, each in its own [S16]/[S17]/[S18]."""
import re
import sys
src, outp = sys.argv[1:3]
OPENED = [src]
txt = open(src, encoding='utf-8').read().split('\n')
WATCHED = ['lapIter', 'visitedIter', 'lapVisited', 'lapSymbols', 'itinerary', 'visitCount', 'W', 'step', 'returnTime',
           'countersIter', 'historyParity', 'stageRecord', 'blank', 'stage13Alternative', 'stage13Change',
           'changedField', 'blankStage13', 'blankStage12', 'blankCore', 'blankRing', 'blankLap10Trace',
           'blankReturnChange', 'BlankReturnDataEq', 'AdmissibleChange', 'GammaCell', 'GammaCells', 'AttachedCells',
           'UntouchedDuring', 'alternatingSum', 'columnChangeParity']
STRICT = ['lapIter', 'visitedIter', 'lapVisited', 'lapSymbols', 'itinerary', 'visitCount', 'W', 'step', 'returnTime',
          'countersIter', 'historyParity', 'blankStage', 'blankCore', 'blankRing', 'blankLap10Trace']
EXTRA = ['Untouched', 'CompanionCell', 'OnGamma', 'OnCompanion', 'changeMask', 'AtOrigin', 'MeetsLine', 'axisEdge',
         'BlockAligned', 'FiniteRotorSupport', 'FinitePorts', 'tiling', 'toggleOn', 'pairChange', 'stage13Candidate',
         'changeContribution', 'flip0', 'paritySign', 'Exchanged', 'run', 'initial', 'WalkerState']
ALLOWED_LIST = {'blankCore': 'S16', 'blankRing': 'S17', 'blankLap10Trace': 'S18'}
def short(n):
    for pre in ('TurmiteLean.Parity.', 'TurmiteLean.'):
        if n.startswith(pre):
            return n[len(pre):]
    return n
def hit(n, w):
    s = short(n)
    if w == 'blankStage':
        return s.startswith('blankStage')
    return s == w or s.startswith(w + '.')
rows = []   # (label, section, name, count)
cur = None
for l in txt:
    m = re.match(r'^\[([A-Z0-9.]+)\] (\S+)\s+\(', l)
    if m:
        cur = m.group(1)
        continue
    if l.startswith('WATCHED'):
        break
    s = re.match(r'^\s+message (\d+), \[(.*?)\] \((\d+)\): (.*)$', l)
    if s and cur:
        sec = s.group(2)
        for ent in s.group(4).split(', '):
            e = re.match(r'^(\S+) ↦ (\d+)$', ent.strip())
            if e:
                rows.append((cur, 'msg%s %s' % (s.group(1), sec), e.group(1), int(e.group(2))))
def kind(sec):
    if 'unfolded' in sec:
        return 'UNFOLDED'
    if 'def_eq heuristic' in sec:
        return 'HEURISTIC'
    if 'instances' in sec:
        return 'INSTANCES'
    return 'OTHER'
L = ['Elaboration diagnostics by section kind (diag_summary.py, python3 -I; input: %s).' % src,
     'UNFOLDED = an elaborator `reduction unfolded (reducible) declarations` or a `kernel unfolded declarations` entry;',
     'HEURISTIC = the `def_eq heuristic for solving f a =?= f b` section (two applications of the same constant compared',
     'argument by argument instead of unfolding it). Entries are (declaration label: message section ↦ count).', '']
fail = 0
for group, names in (('WATCHED (brief step 5(b))', WATCHED + ['blankStage']), ('OTHER DEFINITIONS (listed for reasons)', EXTRA)):
    L.append('== ' + group)
    for w in names:
        ents = [(lab, sec, n, c) for lab, sec, n, c in rows if hit(n, w)]
        un = ['%s: %s %s ↦ %d' % (lab, sec, short(n), c) for lab, sec, n, c in ents if kind(sec) == 'UNFOLDED']
        he = ['%s: %s %s ↦ %d' % (lab, sec, short(n), c) for lab, sec, n, c in ents if kind(sec) == 'HEURISTIC']
        ot = ['%s: %s %s ↦ %d' % (lab, sec, short(n), c) for lab, sec, n, c in ents if kind(sec) not in ('UNFOLDED', 'HEURISTIC')]
        L.append('  %s' % w)
        L.append('     UNFOLDED : %s' % ('; '.join(un) or 'none'))
        L.append('     HEURISTIC: %s' % ('; '.join(he) or 'none'))
        if ot:
            L.append('     OTHER    : %s' % '; '.join(ot))
        if w in STRICT:
            for lab, sec, n, c in ents:
                if kind(sec) == 'UNFOLDED' and not (w in ALLOWED_LIST and lab == ALLOWED_LIST[w]):
                    fail += 1
                    L.append('     FAIL: strict name %s UNFOLDED in [%s]' % (w, lab))
L.append('')
L.append('STRICT names %s in an UNFOLDED section outside their permitted list goal: %s' % (STRICT, fail or 'none'))
L.append('files opened: ' + ', '.join(OPENED))
open(outp, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
print('\n'.join(L))
sys.exit(0 if fail == 0 else 1)
