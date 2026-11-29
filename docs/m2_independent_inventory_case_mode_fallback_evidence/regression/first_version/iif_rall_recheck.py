"""iif_rall_recheck.py -- a CORRECTED expectation evaluated, after the run, on the recorded standard output of the one
full run R-all of record (A/w2); no run is made. iif_audit.py's R-all expectation of the stage's printed lines was wrong
in two ways (failures.txt F-4): its filter 'plateau terminal-sliding' also catches the driver's own line, and it
expected the scan to count 7 files, while the state ALL holds 8 (TurmiteLean/Highways/PlateauTerminalSliding: the four
modules and the fixture module ReviewKernelNames.lean; scripts/plateau_terminal_sliding: KernelAudit.lean,
TheoremStatements.lean and the driver KernelReference.lean). The previous milestone's R-all printed 7 for the same state
without the driver (OLD/regression/audit/full_runs/R-all_output.txt line 8).
Usage: python3 -I iif_rall_recheck.py W     (prints its findings; writes nothing)"""
import glob, os, re, sys

W = os.path.realpath(sys.argv[1])
logs = sorted(l for l in glob.glob(os.path.join(W, 'logs', '*_full_R-all.txt')))
assert len(logs) == 1, logs
text = open(logs[0], encoding='utf-8').read()
m = re.search(r'output (\S+)\.out/\.err; EVIDENCE=(\S+)', text)
out = open(m.group(1) + '.out', 'rb').read().decode('utf-8', 'replace').split('\n')
state = re.search(r'diff against the pristine copy: (\S+)', text).group(1)
created = re.findall(r'^\+\+\+ (\S+)', open(state, encoding='utf-8').read(), re.M)
print(f'R-all log {logs[0]}')
print(f'  run output {m.group(1)}.out: {len(out)} lines; state diff {state}')
want = ['Proof-source scan passed for 8 plateau terminal-sliding Lean files.',
        'Kernel dependency audit passed for 112 plateau terminal-sliding declarations.',
        'Independent kernel inventory: 112 plateau terminal-sliding declarations; the delivered identity stream and '
        'transcript are the ones this environment requires.']
for w in want:
    n = out.count(w)
    print(f'  {"MET    " if n == 1 else "NOT MET"} exactly once in the run\'s standard output ({n}): {w!r}')
print(f'  the .lean files the state changed or created in the two scanned folders (from the state diff): '
      f'{sorted(c for c in created if c.endswith(".lean") and ("PlateauTerminalSliding/" in c or "plateau_terminal_sliding/" in c))}')
print(f'  last line of the run\'s standard output: {[l for l in out if l.strip()][-1]!r}')
