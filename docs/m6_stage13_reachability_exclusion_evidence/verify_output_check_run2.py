"""Check of verifier RUN 2 (Phase A2; derived from verify_output_check.py, run-2 file names only). Reads A/verify_parity_run2_output.txt, A/verify_parity_run2_exit.txt
and A/verify_parity.sh (the placed verifier's text, for the compile-loop list); prints every file it opened. Exit 0 iff:
exit status 0; last line `verify_parity: PASS`; zero lines containing `warning` or `error` (case-insensitive); one
`Compiled TurmiteLean/Parity/<m>.lean` line per entry of the compile loop (235), in the loop's order; the proof-source
scan line names 237 files; `Prepared signatures for 6602 …`; `Kernel dependency audit passed for 11354 …`;
`Preserved all 548 baseline named signatures and 1198 kernel dependency records.`"""
import re, sys
A = '/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/s13rx/'
OPENED = []
def rd(p):
    OPENED.append(p)
    return open(p, encoding='utf-8').read()
out = rd(A + 'verify_parity_run2_output.txt')
ex = rd(A + 'verify_parity_run2_exit.txt').strip()
vs = rd(A + 'verify_parity.sh')
lines = out.split('\n')
if lines and lines[-1] == '':
    lines = lines[:-1]
loop = re.search(r'^for module in (.*); do$', vs, flags=re.M).group(1).split()
comp = [re.match(r'^Compiled TurmiteLean/Parity/(\S+)\.lean$', l).group(1) for l in lines
        if re.match(r'^Compiled TurmiteLean/Parity/(\S+)\.lean$', l)]
we = [l for l in lines if re.search(r'warning|error', l, re.I)]
def find(pat):
    return [l for l in lines if re.search(pat, l)]
checks = [
    ('exit status recorded: %s' % ex, ex == 'exit=0'),
    ('last line: %r' % (lines[-1] if lines else None), bool(lines) and lines[-1] == 'verify_parity: PASS'),
    ('lines containing warning/error (case-insensitive): %d' % len(we), not we),
    ('Compiled lines: %d; compile-loop entries: %d; same names in the same order: %s' % (len(comp), len(loop), comp == loop),
     comp == loop and len(comp) == 235),
    ('proof-source scan line: %s' % find(r'^Proof-source scan passed'), find(r'^Proof-source scan passed') == ['Proof-source scan passed for 237 Lean files.']),
    ('signature line: %s' % find(r'^Prepared signatures'), find(r'^Prepared signatures') == ['Prepared signatures for 6602 named parity-certificate declarations.']),
    ('kernel audit line: %s' % find(r'^Kernel dependency audit passed'), find(r'^Kernel dependency audit passed') == ['Kernel dependency audit passed for 11354 parity-certificate declarations.']),
    ('foundations line: %s' % find(r'^Only standard Lean foundations'), len(find(r'^Only standard Lean foundations')) == 1),
    ('preservation line: %s' % find(r'^Preserved all'), find(r'^Preserved all') == ['Preserved all 548 baseline named signatures and 1198 kernel dependency records.']),
    ('build lines: %s' % find(r'^Build completed'), len(find(r'^Build completed')) >= 1),
]
ok = True
for label, c in checks:
    print('%s  %s' % ('PASS' if c else 'FAIL', label))
    ok &= c
print('total output lines: %d' % len(lines))
print('files opened:', ', '.join(OPENED))
print('VERIFY OUTPUT CHECK', 'PASS' if ok else 'FAIL')
sys.exit(0 if ok else 1)
