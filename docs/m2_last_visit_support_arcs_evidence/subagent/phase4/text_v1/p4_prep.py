"""Phase 4 preparation (maker: the subagent). Text processing only; it starts no process and reads named files only
(no wildcard, no directory walk under TurmiteLean/; none of the six closed modules).

Writes, each a new file (mode 'x'):
  A/final/p4_prep_out.txt        counts used by the report (run outputs, build logs, controls, conformance files,
                                 the comparison of the two re-proved helpers with their originals, clock entries)
  A/final/inventory_table.md     the table of the 33 declarations of the run of record (index, kind, module, name,
                                 dependencies), decoded from its declarations file and joined with its axiom audit
  A/final/snapshot_table.md      the table of the seven new source files (path, lines, bytes, sha256)
"""
import collections
import hashlib
import re

A = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs'
WT = '/Users/liamwelsh/.codex/worktrees/m2-last-visit-two-support-arcs-2026-12-12-5a5180c0/turmite-lean'
REC = '/private/tmp/claude-501/s/287161708042/scratchpad/lvs_record/focused_last_visit_support_arcs'
out = []


def lines_of(path):
    with open(path, encoding='utf-8') as h:
        text = h.read()
    ls = text.split('\n')
    if text.endswith('\n'):
        ls.pop()
    return ls


# 1. run outputs and build logs
BUILT = re.compile(r'^\S \[\d+/\d+\] Built (\S+)')
REPLAYED = re.compile(r'^\S \[\d+/\d+\] Replayed (\S+)')
runs = ['record_parity_run.txt', 'record_f2f3_run.txt', 'record_trc_run.txt', 'record_lrs_run.txt',
        'record_sss_run.txt', 'record_fcv_run.txt', 'record_ags_run.txt', 'record_neh_run.txt', 'record_lvs_run.txt',
        'record_build_run.txt', 'dev_run_1.txt', 'dev_run_2.txt', 'build_LastVisit.txt', 'build_LastVisit_2.txt',
        'build_LastVisit_3.txt', 'build_SupportArcs.txt', 'build_SupportArcs_2.txt', 'build_repository.txt',
        'build_repository_2.txt', 'lean_LastVisit.txt', 'lean_LastVisit_2.txt', 'lean_LastVisit_3.txt',
        'lean_SupportArcs.txt', 'lean_SupportArcs_2.txt']
out.append('== run outputs and build logs: lines | Built | Replayed | Compiled | warning/error lines | last line')
for name in runs:
    ls = lines_of(f'{A}/{name}')
    built = [m.group(1) for m in (BUILT.match(x) for x in ls) if m]
    repl = [m.group(1) for m in (REPLAYED.match(x) for x in ls) if m]
    comp = [x for x in ls if x.startswith('Compiled ')]
    warn = [x for x in ls if re.search('warning|error', x, re.I)]
    out.append(f'{name} | {len(ls)} | {len(built)} | {len(repl)} | {len(comp)} | {len(warn)} | {ls[-1] if ls else ""}')
    if 0 < len(built) <= 12:
        out.append(f'    Built: {", ".join(built)}')
    if name == 'record_parity_run.txt':
        parity = sum(1 for b in built if b.startswith('TurmiteLean.Parity.'))
        highways = sum(1 for b in built if b.startswith('TurmiteLean.Highways.'))
        out.append(f'    Built under TurmiteLean.Parity.: {parity}; under TurmiteLean.Highways.: {highways}')

# 2. controls
out.append('== controls (results.txt and results_2d.txt): rows, names, by program, by exit status')
for name in ['controls/results.txt', 'controls/results_2d.txt']:
    ls = lines_of(f'{A}/{name}')
    rows = [x.split(' | ') for x in ls[1:] if x.strip()]
    names = [r[0] for r in rows]
    prog = collections.Counter()
    for r in rows:
        cmd = r[-1]
        if 'check_outputs.py check' in cmd:
            prog['check'] += 1
        elif 'check_outputs.py scan' in cmd:
            prog['scan'] += 1
        elif 'verify_plateau_last_visit_support_arcs.sh' in cmd:
            prog['shell'] += 1
        else:
            prog['other'] += 1
    status = collections.Counter(r[1] for r in rows)
    out.append(f'{name}: rows {len(rows)}, distinct names {len(set(names))}, by program {dict(prog)}, '
               f'by exit status {dict(sorted(status.items()))}')
    out.append('    ' + ' '.join(f'{r[0]}:{r[1]}' for r in rows))

# 3. conformance files
out.append('== conformance files: lines, examples')
for name in ['conform.lean', 'conform_2.lean', 'conform_out.txt', 'conform_2_out.txt']:
    ls = lines_of(f'{A}/{name}')
    ex = sum(1 for x in ls if x.startswith('example'))
    out.append(f'{name}: {len(ls)} lines; lines beginning with example: {ex}')

# 4. the two re-proved helpers against their originals (text comparison of named lines)
sa = lines_of(f'{WT}/TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean')
sg = lines_of(f'{WT}/TurmiteLean/Highways/PlateauFirstContactVisitCount/ShortestGap.lean')
for (a1, a2, b1, b2, what) in [(102, 112, 259, 269, 'history_label_succ'),
                               (115, 151, 303, 339, 'onGamma_succ_xor_succ_succ')]:
    x = sa[a1 - 1:a2]
    y = sg[b1 - 1:b2]
    diff = [i for i, (p, q) in enumerate(zip(x, y)) if p != q]
    out.append(f'{what}: SupportArcs.lean {a1}-{a2} ({len(x)} lines) against ShortestGap.lean {b1}-{b2} '
               f'({len(y)} lines): identical line by line: {x == y}; differing line offsets: {diff}')
    out.append(f'    first line here: {x[0]!r}')
    out.append(f'    last line here: {x[-1]!r}; next line of ShortestGap.lean: {sg[b2]!r}')

# 5. clock entries of Phases 1 and 2 (label and reading)
out.append('== clock entries up to the end of Phase 2d (label | reading)')
cl = lines_of(f'{A}/clock.txt')
i = 0
while i < len(cl) - 1:
    if re.match(r'^(Sun|Sat) Dec', cl[i + 1]):
        out.append(f'{cl[i]} | {cl[i + 1]}')
        if cl[i].startswith('PHASE 2d step 6'):
            break
        i += 2
    else:
        out.append(f'(unpaired) {cl[i]}')
        i += 1

# 6. the inventory table of the run of record


def decode(field):
    parts = field.split('/')
    comps = []
    for p in parts[1:]:
        if p.startswith('s:'):
            comps.append(bytes.fromhex(p[2:]).decode('utf-8'))
        elif p.startswith('n:'):
            comps.append(p[2:])
        else:
            raise ValueError(p)
    assert len(comps) == int(parts[0]), field
    return '.'.join(comps)


decl = lines_of(f'{REC}/plateau_last_visit_support_arcs_kernel_declarations.txt')
audit_raw = lines_of(f'{REC}/plateau_last_visit_support_arcs_kernel_axiom_audit.txt')
audit = []
for x in audit_raw:
    if x.startswith(' ') and audit:
        audit[-1] += ' ' + x.strip()
    else:
        audit.append(x)
deps = {}
for x in audit:
    m = re.match(r"^'(.+)' (depends on axioms: \[(.*)\]|does not depend on any axioms)$", x)
    assert m, x
    deps[m.group(1)] = m.group(3).replace(' ,', ',') if m.group(3) is not None else '(none)'
rows = []
header = decl[0]
for x in decl[1:]:
    f = x.split(' ')
    if f[0] != 'I':
        continue
    idx, kind, mod, name = int(f[1]), f[2], decode(f[3]), decode(f[4])
    rows.append((idx, kind, mod, name, deps[name]))
table = ['| # | kind | module | name | dependencies |', '|---:|---|---|---|---|']
cls = collections.Counter()
depc = collections.Counter()
for idx, kind, mod, name, dep in rows:
    short = mod.split('.')[-1]
    if name.startswith('_private.'):
        c = 'generated (private)' if '._proof_' in name else 'declared private'
    else:
        c = 'public generated' if '._proof_' in name else 'public declared'
    cls[(short, c)] += 1
    depc[dep] += 1
    table.append(f'| {idx} | {kind} | {short} | `{name}` | {dep} |')
with open(f'{A}/final/inventory_table.md', 'x', encoding='utf-8') as h:
    h.write('\n'.join(table) + '\n')
out.append(f'== inventory of the run of record: header {header!r}; rows {len(rows)}; names joined with the audit: '
           f'{sum(1 for r in rows if r[3] in deps)}; audit entries {len(deps)}')
out.append(f'    by module and class: {dict(sorted(cls.items()))}')
out.append(f'    dependency lists: {dict(depc)}')
out.append(f'    kinds: {dict(collections.Counter(r[1] for r in rows))}')

# 7. the snapshot table of the seven new source files
files = ['TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean',
         'TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean',
         'scripts/plateau_last_visit_support_arcs/KernelAudit.lean',
         'scripts/plateau_last_visit_support_arcs/TheoremStatements.lean',
         'scripts/plateau_last_visit_support_arcs/check_outputs.py',
         'scripts/plateau_last_visit_support_arcs/expected_theorem_statements.txt',
         'scripts/plateau_last_visit_support_arcs/verify_plateau_last_visit_support_arcs.sh']
snap = ['| file | lines | bytes | sha256 |', '|---|---:|---:|---|']
for p in files:
    with open(f'{WT}/{p}', 'rb') as h:
        data = h.read()
    nl = data.count(bytes([10]))
    snap.append(f'| `{p}` | {nl} | {len(data)} | `{hashlib.sha256(data).hexdigest()}` |')
with open(f'{A}/final/snapshot_table.md', 'x', encoding='utf-8') as h:
    h.write('\n'.join(snap) + '\n')
out.append('== snapshot table')
out.extend(snap)

with open(f'{A}/final/p4_prep_out.txt', 'x', encoding='utf-8') as h:
    h.write('\n'.join(out) + '\n')
print('\n'.join(out))
