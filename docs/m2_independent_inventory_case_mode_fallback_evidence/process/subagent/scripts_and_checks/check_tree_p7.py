"""check_tree_p7.py -- Phase 7 step 4: the check of the final map A/last_map_final.tsv and of the staging tree
A/last_stage built from it (A/last_stage/place, A/last_stage/MANIFEST.txt), read only. Writes
A/check_tree_p7_output.txt (mode 'x'). The map: every line holds two TAB-separated fields; every source exists below SP
as a regular file outside the repository; no destination twice; no forbidden suffix (.lean .olean .ilean .ndjson);
every destination lies in the evidence folder or is the report file; the isolated copy is a source only for the
fixture run's two labelled outputs; no disk image, mount, shim, replica or pristine copy is a source; from the derived
working folders only results.json (the checks of the earlier map checkers). The tree: the manifest lists exactly the
files under place/ and every map row but the one written after this check (its own output); every file has the sha256
and the size of its manifest line and equals its source byte for byte; files mode 644, directories 755; no link; no
destination exists in the repository; no path that the session's manifest (SP/iif_stage_2/MANIFEST.txt) holds; none
of the fourteen outputs of the run; not process/inventory.txt. The README's names: every backticked file or folder name
of the third README (IN7/texts/evidence_README.md) is in this tree, in the session's manifest, among the fourteen files
of EV, in the repository, or is process/inventory.txt (step 5). ASCII. Usage: python3 -I check_tree_p7.py"""
import hashlib, os, re, stat

SP = os.path.dirname(os.path.dirname(os.path.realpath(os.path.abspath(__file__))))
A = os.path.join(SP, 'iif')
IN7 = os.path.join(SP, 'iif_inputs_phase7')
REPO = '/Users/liamwelsh/Claude/turmite-lean'
EVR = 'docs/m2_independent_inventory_case_mode_fallback_evidence'
REPORT = 'docs/m2_independent_inventory_case_mode_fallback_report.md'
STAGE = os.path.join(A, 'last_stage')
PLACE = os.path.join(STAGE, 'place')
LATER = f'{EVR}/process/subagent/scripts_and_checks/check_tree_p7_output.txt'
FORBIDDEN = ('.lean', '.olean', '.ilean', '.ndjson')
ELL = '…'
OUT = open(os.path.join(A, 'check_tree_p7_output.txt'), 'x', encoding='utf-8')
RES = []


def say(s=''):
    OUT.write(s + '\n')
    print(s)


def check(ok, what):
    RES.append(ok)
    say(('ok   ' if ok else 'FAIL ') + what)


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


raw = open(os.path.join(A, 'last_map_final.tsv'), encoding='utf-8').read().split('\n')
rows = [tuple(l.split('\t')) for l in raw if l]
say(f'check_tree_p7.py -- A/last_map_final.tsv: {len(rows)} rows')
say('-- the map')
check(all(len(r) == 2 for r in rows), 'every line holds exactly two TAB-separated fields')
srcs = {d: s for d, s in rows}
miss = [s for d, s in rows if d != LATER and not os.path.isfile(os.path.join(SP, s))]
check(not miss, f'every source exists below SP as a file (the check output excepted: written after this check) ({miss[:3]})')
links = [s for d, s in rows if os.path.islink(os.path.join(SP, s))]
check(not links, f'no source is a link ({links[:3]})')
inrepo = [s for d, s in rows if os.path.realpath(os.path.join(SP, s)).startswith(REPO + '/')]
check(not inrepo, f'no source lies inside the repository ({inrepo[:3]})')
dests = [d for d, s in rows]
check(len(dests) == len(set(dests)), 'no destination occurs twice')
check(not [d for d in dests if d.endswith(FORBIDDEN)], 'no destination ends in a forbidden suffix')
check(all(d.startswith(EVR + '/') or d == REPORT for d in dests), 'every destination lies in the evidence folder or is the report file')
check(dests.count(REPORT) == 1 and srcs[REPORT] == 'iif/main_text_v4.md', 'the report file is mapped once, from the fourth version')
iso = [s for d, s in rows if '/iso/' in s or s.startswith(('iif/w3/iso', 'iif/w2/iso'))]
check(len(iso) == 2 and all(d.startswith(EVR + '/regression/audit/fixture_run/LABELLED_fixture_run_') for d, s in rows if s in iso),
      f'the isolated copy is a source only for the fixture run\'s two labelled outputs ({len(iso)})')
check(not [s for d, s in rows if s.endswith('.dmg') or '/mnt/' in s or '/shims/' in s or '/replica/' in s or '/iso_pristine/' in s],
      'no disk image, mount, shim, replica or pristine copy is a source')
check(not [s for d, s in rows if '/derived/' in s and not s.endswith('/results.json')], 'from derived folders only results.json')
say('-- the tree')
man = {}
for l in open(os.path.join(STAGE, 'MANIFEST.txt'), encoding='utf-8').read().split('\n'):
    if l.strip():
        f = l.split()
        man[f[2]] = (f[0], int(f[1]), f[4])
files, dirs, tlinks = [], [], []
for root, dn, fn in os.walk(PLACE):
    for n in dn:
        p = os.path.join(root, n)
        (tlinks if os.path.islink(p) else dirs).append(p)
    for n in fn:
        p = os.path.join(root, n)
        (tlinks if os.path.islink(p) else files).append(p)
rel = sorted(os.path.relpath(p, PLACE) for p in files)
check(not tlinks, f'no link in the tree ({len(tlinks)})')
check(set(rel) == set(man), f'the manifest lists exactly the {len(rel)} files of the tree')
check(set(man) == set(dests) - {LATER}, f'the manifest holds every map row but the check output ({len(set(dests) - {LATER} - set(man))} missing)')
bad = [r for r in rel if (sha(os.path.join(PLACE, r)), os.path.getsize(os.path.join(PLACE, r))) != man[r][:2]]
check(not bad, f'every file has the sha256 and the size of its manifest line ({bad[:3]})')
nsrc = [r for r in rel if open(os.path.join(PLACE, r), 'rb').read() != open(os.path.join(SP, srcs[r]), 'rb').read()
        or man[r][2] != 'SP/' + srcs[r]]
check(not nsrc, f'every file equals its source byte for byte, and the manifest names that source ({nsrc[:3]})')
fm = [r for r in rel if stat.S_IMODE(os.lstat(os.path.join(PLACE, r)).st_mode) != 0o644]
dm = [os.path.relpath(d, PLACE) for d in dirs if stat.S_IMODE(os.lstat(d).st_mode) != 0o755]
check(not fm and not dm, f'files mode 644, directories 755 ({len(dirs)} directories; {fm[:2]} {dm[:2]})')
check(not [r for r in rel if os.path.lexists(os.path.join(REPO, r))], 'no destination exists in the repository')
check(not [r for r in rel if not (r.startswith(EVR + '/') or r == REPORT)], 'no path outside the report file and the evidence folder')
theirs = {l.split()[2] for l in open(os.path.join(SP, 'iif_stage_2', 'MANIFEST.txt'), encoding='utf-8').read().split('\n') if l.strip()}
check(not (set(rel) & theirs) and LATER not in theirs, 'no path that the session\'s manifest holds')
ev_now_14 ={EVR + '/' + n for n in ('toolchain.txt', 'kernel_axiom_audit.txt', 'theorem_statements.txt',
             'highways_kernel_axiom_audit.txt', 'highways_theorem_statements.txt', 'plateau_kernel_axiom_audit.txt',
             'plateau_theorem_statements.txt', 'plateau_separation_kernel_axiom_audit.txt',
             'plateau_separation_theorem_statements.txt', 'plateau_first_contact_kernel_axiom_audit.txt',
             'plateau_first_contact_theorem_statements.txt', 'plateau_terminal_sliding_kernel_axiom_audit.txt',
             'plateau_terminal_sliding_theorem_statements.txt', 'plateau_terminal_sliding_kernel_identities.txt')}
check(not (set(rel) & ev_now_14), 'none of the fourteen outputs of the run')
check(EVR + '/process/inventory.txt' not in set(rel) | set(dests), 'not process/inventory.txt')
say('-- the README\'s names (third version)')
readme = open(os.path.join(IN7, 'texts', 'evidence_README.md'), encoding='utf-8').read()
pool = sorted(set(rel) | {LATER} | theirs | ev_now_14 | {EVR + '/process/inventory.txt'})
absent, n = [], 0
for tok in dict.fromkeys(re.findall(r'`([^`]+)`', readme)):
    if not (('/' in tok or re.search(r'[\w' + ELL + r']\.(txt|md|py|sh|json|tsv|sha256|diff|lean)$', tok))
            and ' ' not in tok and not tok.startswith('#')):
        continue
    n += 1
    folder = tok.endswith('/')
    t = tok.rstrip('/')
    rx = re.compile('(^|/)' + '.*'.join(re.escape(x) for x in t.split(ELL)) + ('(/|$)' if folder else '$'))
    hit = any(rx.search(p[len(EVR) + 1:] if p.startswith(EVR + '/') else p) or rx.search(p) for p in pool)
    if not hit and not os.path.exists(os.path.join(REPO, t)):
        absent.append(tok)
known = ['lean/m2-independent-inventory-case-mode-fallback-2026-11-29', '.sh.txt', '.lean.txt', 'Lean/Util/CollectAxioms.lean']
check(sorted(absent) == sorted(known), f'{n} names: every one is in this tree, the session\'s manifest, EV, the repository or '
      f'is process/inventory.txt, except the four that are not files of the folder ({absent})')
say(f'RESULT: {sum(RES)} checks met, {len(RES) - sum(RES)} not met')
OUT.close()
