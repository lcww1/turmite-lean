"""iif_r_summary_r2.py -- Phase 2: one table of the controls of SPECIFICATION R of record (A/w3): per control, whether
it exercised the ENTRY POINT or the production comparison DIRECTLY, the exit statuses, and the first line of the
driver's diagnostic (from the results files and logs that iif_audit_r2.py wrote). A byte copy of Phase 1's
iif_r_summary.py, changed only in this docstring and in reading both faultystage logs (X-producer and X-producer-b).
Read-only on W; writes one file (mode 'x').
Usage: python3 -I iif_r_summary_r2.py W OUTFILE"""
import glob, json, os, re, sys

W, OUTF = os.path.realpath(sys.argv[1]), sys.argv[2]
OUT = open(OUTF, 'x', encoding='utf-8')


def say(line=''):
    OUT.write(line + '\n')
    print(line)


def v7(stdout):
    lines = [l for l in (stdout or '').split('\n') if l]
    if not lines:
        return ''
    first = lines[0]
    i = first.find(': error: ')
    return first[i + 2:] if i >= 0 else first


say(f'r_controls_summary -- from {W}')
for sub in ('prodstage', 'stageall', 'faultystage', 'faultystage_X-producer-b'):
    logs = sorted(glob.glob(os.path.join(W, 'logs', f'*_{sub}.txt')))
    for lg in logs:
        text = open(lg, encoding='utf-8').read()
        res = re.findall(r'RESULT: (.*)', text)
        say(f'[{sub}] {os.path.basename(lg)}: {res[-1] if res else "?"}')
        for l in text.splitlines():
            if 'DIRECT' in l or 'FIXTURE COUNT' in l or 'X-producer-d' in l or 'X-producer-b-d' in l:
                say('    ' + l.strip()[:260])
for group in sorted(glob.glob(os.path.join(W, 'derived', 'mutants_*'))):
    rows = json.load(open(os.path.join(group, 'results.json'), encoding='utf-8'))
    say('')
    say(f'=== {os.path.basename(group)}: {len(rows)} rows (DIRECT: the driver line, the copy\'s environment fixed)')
    say(f'{"id":10s} {"env":10s} {"parent blk":10s} {"repaired blk":12s} {"driver":6s} first line of the driver\'s diagnostic')
    for r in rows:
        say(f'{r["id"]:10s} {r.get("environment", ""):10s} {str(r.get("parent_block_exit", "-")):10s} '
            f'{str(r.get("repaired_block_exit", "-")):12s} {str(r.get("driver_exit")):6s} {v7(r.get("driver_stdout"))[:200]}')
ev = sorted(glob.glob(os.path.join(W, 'derived', 'evidence_*', 'results.json')))
for e in ev:
    rows = json.load(open(e, encoding='utf-8'))
    say('')
    say(f'=== {os.path.dirname(e)}: {len(rows)} labelled copies (repaired final block; then the driver, DIRECT)')
    say(f'  rejected by the repaired block: {sum(1 for r in rows if r["met"])}; same exit and reason as OLD: '
        f'{sum(1 for r in rows if r.get("same_as_old"))} of {sum(1 for r in rows if "same_as_old" in r)}; driver non-zero '
        f'with V7: {sum(1 for r in rows if r.get("driver_exit", 0) != 0 and ": error: V7: " in r.get("driver_stdout", ""))}')
    for r in rows:
        say(f'  {r["id"]:14s} block exit {r["repaired_exit"]} {r["repaired_last"][:90]!r} | driver {r.get("driver_exit")} '
            f'{v7(r.get("driver_stdout"))[:110]}')
for lg in sorted(glob.glob(os.path.join(W, 'logs', '*_full_*.txt')) + glob.glob(os.path.join(W, 'logs', '*_parentfull_*.txt'))):
    if lg.endswith('_script_used.py'):
        continue
    text = open(lg, encoding='utf-8').read()
    res = re.findall(r'RESULT: (.*)', text)
    say('')
    say(f'[ENTRY POINT] {os.path.basename(lg)}: {res[-1] if res else "?"}')
    for l in text.splitlines():
        if l.startswith('  FULL RUN') or "the driver's line" in l or l.startswith('    V7 | ') or 'terminal-sliding lines printed' in l:
            say('    ' + l.strip()[:300])
OUT.close()
