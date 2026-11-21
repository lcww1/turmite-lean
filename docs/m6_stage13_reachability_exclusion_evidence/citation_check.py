"""Citation check of the placed report of the m6-stage13-reachability-exclusion milestone (brief step 18; Phase B).
Every citation `name` (File.lean:N) of docs/m6_stage13_reachability_exclusion_report.md (the name and the parenthesis
may be separated by white space, a line break included) must sit at its DECLARING line: line N of
TurmiteLean/Parity/File.lean is a declaration of exactly `name` (attributes and modifiers allowed). For a reviewed
declaration the session's declaration index OPEN/decl_index.tsv must give the same file and line; a new declaration (in
one of the three new modules) must be absent from that index. Every cited file must be one of the files written out
below (no path is built from a citation), and every reviewed one must be listed in OPEN/lean_files_nonreplay.txt (so
that no closed module is opened). Also: no "(File.lean:N)" without a backticked name before it; lines 2-187 (the
subagent's part, the title excepted) are at most 110 characters wide. Prints every file it opened. Exit 0 iff all pass.
Usage: python3 -I citation_check.py
"""
import hashlib, re, sys
REPORT = '/Users/liamwelsh/Claude/turmite-lean/docs/m6_stage13_reachability_exclusion_report.md'
REPORT_SHA = '8742f303bb0a1ba97c216e92de0fce0627605285a6a276d73d08c06b8e006a78'
INDEX = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx_inputs_open/decl_index.tsv'
NONREPLAY = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx_inputs_open/lean_files_nonreplay.txt'
NEW = ('ReturnChronology.lean', 'Stage13ReturnWindow.lean', 'Stage13ReachabilityExclusion.lean')
FILES = {
    'ReturnChronology.lean': ('TurmiteLean/Parity/ReturnChronology.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/ReturnChronology.lean'),
    'Stage13ReturnWindow.lean': ('TurmiteLean/Parity/Stage13ReturnWindow.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Stage13ReturnWindow.lean'),
    'Stage13ReachabilityExclusion.lean': ('TurmiteLean/Parity/Stage13ReachabilityExclusion.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Stage13ReachabilityExclusion.lean'),
    'BlankStage89.lean': ('TurmiteLean/Parity/BlankStage89.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/BlankStage89.lean'),
    'BlankStage1213.lean': ('TurmiteLean/Parity/BlankStage1213.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/BlankStage1213.lean'),
    'NonRepetition.lean': ('TurmiteLean/Parity/NonRepetition.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/NonRepetition.lean'),
    'BoundedReturns.lean': ('TurmiteLean/Parity/BoundedReturns.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/BoundedReturns.lean'),
    'Returns.lean': ('TurmiteLean/Parity/Returns.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Returns.lean'),
    'AdmissibleChange.lean': ('TurmiteLean/Parity/AdmissibleChange.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/AdmissibleChange.lean'),
    'Stage13ZeroForcing.lean': ('TurmiteLean/Parity/Stage13ZeroForcing.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Stage13ZeroForcing.lean'),
    'ReturnDataBridge.lean': ('TurmiteLean/Parity/ReturnDataBridge.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/ReturnDataBridge.lean'),
    'CollisionRunConstraints.lean': ('TurmiteLean/Parity/CollisionRunConstraints.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/CollisionRunConstraints.lean'),
    'DecisionDomains.lean': ('TurmiteLean/Parity/DecisionDomains.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/DecisionDomains.lean'),
    'Companions.lean': ('TurmiteLean/Parity/Companions.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Companions.lean'),
    'Transport.lean': ('TurmiteLean/Parity/Transport.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/Transport.lean'),
    'VisitFluxRuns.lean': ('TurmiteLean/Parity/VisitFluxRuns.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/VisitFluxRuns.lean'),
    'VisitFluxAxis.lean': ('TurmiteLean/Parity/VisitFluxAxis.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/VisitFluxAxis.lean'),
    'ChangeSymbols.lean': ('TurmiteLean/Parity/ChangeSymbols.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/ChangeSymbols.lean'),
    'ChangeParityCount.lean': ('TurmiteLean/Parity/ChangeParityCount.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/ChangeParityCount.lean'),
    'AxisIncidence.lean': ('TurmiteLean/Parity/AxisIncidence.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/AxisIncidence.lean'),
    'VisitedSet.lean': ('TurmiteLean/Parity/VisitedSet.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/VisitedSet.lean'),
    'ReturnDataInjectivity.lean': ('TurmiteLean/Parity/ReturnDataInjectivity.lean', '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/ReturnDataInjectivity.lean'),
}
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque)\s+([\w.']+)")
OPENED = []
def rd(p):
    OPENED.append(p)
    return open(p, encoding='utf-8').read()
ok = True
def check(label, cond):
    global ok
    print('%s  %s' % ('PASS' if cond else 'FAIL', label))
    ok &= bool(cond)
raw = open(REPORT, 'rb').read()
OPENED.append(REPORT)
check('report sha256 %s... (%d lines, %d bytes)' % (REPORT_SHA[:8], raw.count(b'\n'), len(raw)),
      hashlib.sha256(raw).hexdigest() == REPORT_SHA)
text = raw.decode('utf-8')
lines = text.split('\n')
cites = re.findall(r"`([A-Za-z0-9_.']+)`\s*\(([A-Za-z0-9_]+\.lean):(\d+)\)", text)
paren = re.findall(r"\(([A-Za-z0-9_]+\.lean):(\d+)\)", text)
check('citations found: %d; every "(File.lean:N)" of the report has a backticked name before it (%d occurrences)'
      % (len(cites), len(paren)), len(cites) == len(paren) and len(cites) > 0)
idx = {}
for row in rd(INDEX).split('\n'):
    f = row.split('\t')
    if len(f) >= 5:
        idx.setdefault(f[0], []).append((f[3], f[4]))
nonreplay = set(l.strip() for l in rd(NONREPLAY).split('\n') if l.strip())
unknown = sorted(set(f for _, f, _ in cites if f not in FILES))
check('every cited file is one of the %d files written out in this script: %s' % (len(FILES), unknown or 'yes'), not unknown)
cache = {}
for key in sorted(set(f for _, f, _ in cites if f in FILES)):
    rel, absp = FILES[key]
    if key not in NEW:
        check('%s is listed in lean_files_nonreplay.txt (not a closed module)' % rel, rel in nonreplay)
        if rel not in nonreplay:
            continue
    cache[key] = rd(absp).split('\n')
bad = []
for name, f, n in cites:
    if f not in cache:
        bad.append((name, f, n, 'file not checked'))
        continue
    src = cache[f]
    k = int(n)
    m = DECL.match(src[k - 1]) if 1 <= k <= len(src) else None
    declared = m.group(1) if m else None
    if declared != name:
        bad.append((name, f, n, 'line %s declares %r' % (n, declared)))
        continue
    rows = idx.get(name, [])
    if f in NEW:
        if rows:
            bad.append((name, f, n, 'a new name found in the index: %r' % rows))
    elif (FILES[f][0], n) not in rows:
        bad.append((name, f, n, 'index gives %r' % rows))
for name, f, n in cites:
    print('  %-44s %s:%s' % (name, f, n))
check('every citation at its declaring line (and, for a reviewed name, the same file and line in the index; a new name '
      'absent from it): %d of %d' % (len(cites) - len(bad), len(cites)), not bad)
for b in bad:
    print('  MISMATCH', b)
print('distinct cited names: %d; distinct cited files: %d (new modules: %d)' % (
    len(set(c[0] for c in cites)), len(set(c[1] for c in cites)), len(set(c[1] for c in cites if c[1] in NEW))))
wide = [(i + 1, len(lines[i])) for i in range(1, 187) if len(lines[i]) > 110]
check('lines 2-187 (the subagent\'s part, the title excepted) at most 110 characters: max %d' %
      max(len(lines[i]) for i in range(1, 187)), not wide)
print('line 1 (the fixed title): %d characters (disclosed in the report, §7)' % len(lines[0]))
print('files opened (%d):' % len(OPENED))
for p in OPENED:
    print('  ' + p)
print('CITATION CHECK', 'PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
