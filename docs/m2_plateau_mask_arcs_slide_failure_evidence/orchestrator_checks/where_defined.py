#!/usr/bin/env python3
"""Orchestrator (plateau mask arcs and slide failure): for each identifier that the two new modules' docstrings list as
"Inherited, not reproved" with a module in brackets, find the declaration line(s) in the 329 named Lean files of
lean_files_no_replay.txt (the six closed Replay modules are not in that list and are not opened) and compare the file
with the attribution. Also: every identifier used in backticks in the docstrings' lists is reported if no declaration
is found. Reads the named files only; writes nothing.
usage: python3 -I where_defined.py"""
import re
REPO = '/Users/liamwelsh/Claude/turmite-lean/'
SP = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/'
files = [l.strip() for l in open(SP + 'review_psf/lean_files_no_replay.txt') if l.strip()]
assert len(files) == 329 and not any(re.search(r'BlankReplay|ReplayTraversal', f) for f in files)
CLAIMS = {  # module label in the docstring -> file
    'Contact': 'TurmiteLean/Highways/PlateauFirstContact/Contact.lean',
    'StoppedShadow': 'TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean',
    'Bounds': 'TurmiteLean/Highways/PlateauFirstContact/Bounds.lean',
    'Shadow': 'TurmiteLean/Highways/PlateauSeparation/Shadow.lean',
    'DecisionDomains': 'TurmiteLean/Parity/DecisionDomains.lean',
    'Returns': 'TurmiteLean/Parity/Returns.lean',
    'History': 'TurmiteLean/Parity/History.lean',
    'Decision': 'TurmiteLean/Parity/Decision.lean',
    'Certificate': 'TurmiteLean/Parity/Certificate.lean',
    'Transport': 'TurmiteLean/Parity/Transport.lean',
    'Companions': 'TurmiteLean/Parity/Companions.lean',
    'ComponentToggle': 'TurmiteLean/Parity/ComponentToggle.lean',
    'AdmissibleChange': 'TurmiteLean/Parity/AdmissibleChange.lean',
    'Symbols': 'TurmiteLean/Parity/Symbols.lean',
    'Propagation': 'TurmiteLean/Parity/Propagation.lean',
    'ReturnDataBridge': 'TurmiteLean/Parity/ReturnDataBridge.lean',
    'ShiftedData': 'TurmiteLean/Highways/PlateauTerminalSliding/ShiftedData.lean',
    'Slide': 'TurmiteLean/Highways/PlateauTerminalSliding/Slide.lean',
    'Terminal': 'TurmiteLean/Highways/PlateauTerminalSliding/Terminal.lean',
}
LISTS = {
 'MaskArcs': [('Contact', ['FirstSinglePass']), ('StoppedShadow', ['field_shadow_upto', 'zero_below', 'labelDifference_shift']),
   ('Bounds', ['historyParity_blank_const_off_gamma']), ('Shadow', ['labelDifference', 'returnMask', 'labelDifference_admissible']),
   ('DecisionDomains', ['historyParity', 'originIter_odd', 'lapIter_add']), ('Returns', ['stageCertificate', 'blank', 'blank_blockAligned']),
   ('History', ['stageCertificate_eq_history']), ('Decision', ['companion_label', 'fossil_label', 'parity_zero_add']),
   ('Certificate', ['castOrigin', 'constant_on_connected']),
   ('Transport', ['originIter_eq', 'natParity', 'lapIter', 'UntouchedDuring', 'untouched_iff', 'iter_tile']),
   ('Companions', ['AttachedAt', 'OnCompanion']), ('ComponentToggle', ['toggleOn', 'onCompanion_toggleOn']),
   ('AdmissibleChange', ['AdmissibleChange', 'changeMask']), ('Symbols', ['arcEntry_mem', 'arcEntry_pair', 'parity_cases']),
   ('Propagation', ['parity_double']), ('ReturnDataBridge', ['BlankReturnDataEq'])],
 'SlideFailure': [('Contact', ['SinglePass', 'FirstSinglePass', 'firstSinglePass_exists', 'firstSinglePass_three_le']),
   ('StoppedShadow', ['zero_below']), ('Shadow', ['returnMask', 'returnMask_off_origin_curves']),
   ('ShiftedData', ['original_mask_avoids_K2']), ('Slide', ['two_step_slide_iff']), ('Terminal', ['terminal_alternatives']),
   ('DecisionDomains', ['Node7Domain', 'Node11Domain', 'PiDomain', 'K2', 'GammaCells', 'AttachedCells', 'passCount']),
   ('Companions', ['GammaCell', 'CompanionCell', 'not_gammaCell_iff']), ('Transport', ['lapIter']),
   ('ReturnDataBridge', ['BlankReturnDataEq'])],
}
decl = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:theorem|def|abbrev|structure|inductive|lemma|instance|class)\s+([\w.']+)")
where = {}
for f in files:
    for i, line in enumerate(open(REPO + f, encoding='utf-8'), 1):
        m = decl.match(line)
        if m:
            where.setdefault(m.group(1).split('.')[-1], []).append((f, i))
bad = 0
for mod, groups in LISTS.items():
    print('== %s: %d attributions' % (mod, sum(len(n) for _, n in groups)))
    for label, names in groups:
        for n in names:
            hits = where.get(n, [])
            ok = any(f == CLAIMS[label] for f, _ in hits)
            bad += not ok
            if not ok or len(hits) != 1:
                print('   %-38s claimed %-17s %s | declared at: %s' % (n, label, 'OK' if ok else 'NOT THERE', ', '.join('%s:%d' % h for h in hits) or 'no declaration found'))
print('attributions not confirmed: %d' % bad)
# every lemma or definition name that the proofs use: the backticked names of the docstring lists are the claims; the
# identifiers actually used in the two modules that are declared somewhere but NOT listed are reported here.
for mod, groups in LISTS.items():
    listed = {n for _, names in groups for n in names}
    src = open(REPO + 'TurmiteLean/Highways/PlateauSlideFailure/%s.lean' % mod, encoding='utf-8').read()
    body = src[src.index('namespace TurmiteLean.Highways.PlateauSlideFailure'):]
    body = re.sub(r'/--.*?-/', '', body, flags=re.S)
    body = re.sub(r'--[^\n]*', '', body)
    used = set(re.findall(r"[A-Za-z_][\w']*", body))
    own = set(re.findall(r"(?:theorem|def)\s+([\w']+)", body))
    unlisted = sorted(n for n in used if n in where and n not in listed and n not in own and len(n) > 2)
    print('== %s: project-declared identifiers used in the code but not in its "Inherited" list: %s' % (mod, [(n, ['%s:%d' % (f.rsplit('/', 1)[-1], i) for f, i in where[n]][:3]) for n in unlisted]))
