"""Phase 2 helper (text only): list the lines of the four model program files that hold the strings the permitted
differences (a) to (e) concern, so that every replacement count of make_driver.py can be asserted from the bytes."""
import re

MODEL = '/Users/liamwelsh/Claude/turmite-lean/scripts/plateau_slide_failure/'
FILES = ['KernelAudit.lean', 'TheoremStatements.lean', 'check_outputs.py', 'verify_plateau_slide_failure.sh']
PATTERNS = ['PlateauSlideFailure', 'plateau_slide_failure', 'slide-failure', 'slide failure', 'Slide', 'slide',
            'MaskArcs', 'SlideFailure', 'returnMask_arcs_before_firstSinglePass', 'two_step_slide_fails_iff',
            r'\bthree\b', r'\btwo\b', r'\b3\b', r'\bF2\b', r'\bF3\b', '2026-12-01', 'unchanged', 'terminal',
            r'\btargets?\b', r'\bmodules?\b', r'\bsignatures?\b', r'\btheorems\b', 'statements', 'B9', 'formalise']

for name in FILES:
    text = open(MODEL + name, encoding='utf-8').read()
    lines = text.split('\n')
    print('=' * 100)
    print(name, '| bytes', len(text.encode('utf-8')), '| LF', text.count('\n'))
    for pat in PATTERNS:
        rx = re.compile(pat)
        total = len(rx.findall(text))
        if not total:
            continue
        hits = [k + 1 for k, ln in enumerate(lines) if rx.search(ln)]
        print('  %-42s total %3d  lines %s' % (pat, total, hits))
