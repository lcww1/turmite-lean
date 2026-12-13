#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): write the README of the exporter-and-nanoda evidence. Every
figure is taken by this script from the two captured outputs of the chain (the development run and the run of
record) and from the files of the run of record's workspace; sentences that the outputs cannot supply (when the
subagent was idle, what was compared with what) come from a values file of `KEY = value` lines, each value copied by
me from an output displayed when I wrote it. Text only; starts no process.
usage: python3 -I make_nanoda_readme_lvs.py <development run output> <run of record output> <workspace of the run of record> <values file> <out (must not exist)>"""
import hashlib, json, os, re, sys
dev_p, rec_p, W, vals_p, out = sys.argv[1:6]
assert not os.path.exists(out), out
V = {}
for l in open(vals_p, encoding='utf-8').read().split('\n'):
    if l.strip() and not l.startswith('#'):
        k, v = l.split(' = ', 1); V[k.strip()] = v.strip()
NEED = ('IDLE_DEV', 'IDLE_REC', 'BETWEEN', 'INV_HB1', 'INV_REC', 'SNAPSHOT_CHECK')
for k in NEED: assert V.get(k), k
T = ('topRight_cell_north_history_eq_natParity_last_pass', 'topRight_cell_last_pass_exchanged',
     'topRight_cell_side_history_eq_natParity_last_pass', 'not_both_entry_sides_support_of_gap_three')
NS = 'TurmiteLean.Highways.PlateauLastVisitSupportArcs.'
def parse(p):
    t = open(p, encoding='utf-8').read(); d = {'text': t, 'sha': hashlib.sha256(t.encode()).hexdigest()}
    g = lambda pat, f=0: re.search(pat, t, f)
    d['start'] = g(r'^START (.*)$', re.M).group(1); d['end'] = g(r'^END (.*)$', re.M).group(1)
    d['failed'] = len(re.findall(r'^FAILED', t, re.M))
    m = g(r'modules in the closure: (\d+) \(new PlateauLastVisitSupportArcs modules (\d+), other modules (\d+)\)'); d['mods'] = tuple(int(x) for x in m.groups())
    d['closed'] = g(r'closed Replay modules in the closure \(names only\): (\[[^\]]*\])').group(1)
    m = g(r'built (\d+) modules in ([\d.]+) s; objects: (\d+)'); d['built'] = (int(m.group(1)), m.group(2), int(m.group(3)))
    m = g(r'constants defined by the new modules: (\d+) \| safe (\d+) \(private (\d+)\) \| partial helpers (\d+)'); d['inv'] = tuple(int(x) for x in m.groups())
    d['bymod'] = g(r"constants by module: (\{.*\})").group(1)
    d['nanoda'] = g(r'nanoda stdout: (.*)').group(1); d['stderr'] = int(g(r'nanoda stderr bytes: (\d+)').group(1))
    m = g(r'export bytes: (\d+) \| sha256 ([0-9a-f]{64})'); d['export'] = (int(m.group(1)), m.group(2))
    d['summary'] = json.loads(g(r'^(\{"tag": "focused".*\})$', re.M).group(1))
    d['closure'] = {}
    for n in T:
        m = g(r"%s%s \{'declarations': (\d+), 'new_modules': (\d+), 'other_project': (\d+), 'axioms': (\[[^\]]*\])\}" % (re.escape(NS), n))
        d['closure'][n] = (int(m.group(1)), int(m.group(2)), int(m.group(3)), m.group(4))
    d['readback'] = g(r'read-back stdout: (.*)').group(1)
    d['controls'] = {k: (int(a), int(b)) for k, a, b in re.findall(r'control (valid|illtyped|forbidden)\s+exit\s+(\d+) \(expected\s+(\d+)\)', t)}
    d['valid_out'] = g(r"control valid\s+exit\s+0 \(expected\s+0\) \| stdout '([^']*)'").group(1)
    d['tools_same'] = 'tool hashes unchanged after the run' in t
    d['tools'] = dict(re.findall(r'^tool (\S+): sha256 ([0-9a-f]{64}) \| equals the committed manifest of the reviewed audit: True$', t, re.M))
    d['bydef'] = json.loads(g(r'^(\{\n "records".*?\n\})$', re.M | re.S).group(1))
    d['per'] = dict(re.findall(r'^records per (.*?): (\{.*\})$', t, re.M))
    d['mut'] = {}
    for n in T:
        m = g(r'===== s07 %s (\S+)\nmutated record: line (\d+) of the export;.*\nlines: original (\d+), mutated (\d+) \| differing lines: \[(\d+)\]\nthe differing line differs in the body index only: (\w+) \| mutated export sha256 ([0-9a-f]{64})\ncontrol-mutated-%s exit (\d+) wall_s ([\d.]+)\n.*\noriginal export sha256 unchanged: ([0-9a-f]{64})' % (n, n))
        assert m, n
        d['mut'][n] = dict(at=m.group(1), line=int(m.group(2)), lines=int(m.group(3)), only=m.group(6) == 'True', exit=int(m.group(8)), wall=m.group(9), orig=m.group(10))
    return d
D, Rr = parse(dev_p), parse(rec_p)
for d in (D, Rr):
    assert d['failed'] == 0 and d['stderr'] == 0 and d['tools_same'] and len(d['tools']) == 3
    assert d['controls'] == {'valid': (0, 0), 'illtyped': (101, 101), 'forbidden': (1, 1)}
    assert all(m['exit'] == 101 and m['only'] and m['orig'] == d['export'][1] for m in d['mut'].values())
    assert d['summary']['missing_dependencies'] == 0 and d['summary']['outside_selected_closure'] == 0
    assert sorted(d['summary']['axioms']) == ['Classical.choice', 'Quot.sound', 'propext']
S = Rr['summary']; n_checked = S['checked']
assert Rr['nanoda'] == 'Checked %d declarations with no errors' % n_checked and str(n_checked) in Rr['readback']
c = lambda n: format(n, ',')
snap = [l for l in open(W + '/manifests/snapshot.sha256', encoding='utf-8').read().split('\n') if l.strip()]
new_snap = [l for l in snap if 'PlateauLastVisitSupportArcs' in l]
assert len(new_snap) == 2
same_export = D['export'] == Rr['export']
bd = Rr['bydef']['by_defining_module']
kinds = S['kinds']
mut_rows = '\n'.join('  | `%s` | %s | %s s |' % (n, c(Rr['mut'][n]['line']), Rr['mut'][n]['wall']) for n in T)
clos_rows = '\n'.join('  | `%s` | %s | %d | %s |' % (n, c(Rr['closure'][n][0]), Rr['closure'][n][1], c(Rr['closure'][n][2])) for n in T)
txt = f'''# Focused exporter and nanoda check of the two last-visit and support-arc modules

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2, one Lean, exporter or nanoda
process at a time, each under `nice -n 19` (started so by the helper of the scripts), in a workspace of its own
outside the repository. The eight steps ran as one chain, TWICE (`scripts/run_nanoda_lvs.sh.txt` is the runner;
its argument selects the script set and the workspace):

- a development run from {D['start']} to {D['end']}, on the two modules as the subagent first handed them back
  (`step_outputs/s01_to_s08_first_run_on_the_bytes_of_handback_1_output.txt`);
- THE RUN OF RECORD from {Rr['start']} to {Rr['end']}, on the final bytes of the two modules (their digests are in
  `../orchestrator_checks/frozen_eight.sha256`)
  (`step_outputs/s01_to_s08_run_of_record_output.txt`). {V['BETWEEN']}
  The two runs' exports have {'the same sha256' if same_export else 'DIFFERENT sha256 values (' + D['export'][1][:12] + '… and ' + Rr['export'][1][:12] + '…)'}.

The figures below are the run of record's, except where a sentence names the development run or a comparison that
the session made afterwards. The files under `configs/`, `controls/`, `coverage/`, `logs/` and `manifests/` are the
run of record's: the session's staging tool (`../process/stage_nanoda_lvs.py`) copied them from that run's
workspace, some of them under a name with an inert ending, except two that it wrote itself from files of that
workspace: the joined module build logs (`logs/module-build-logs.txt`) and the digests of the export and the
fixtures (`manifests/exports_and_fixtures.sha256`). The section Files at the end says what `scripts/` and
`step_outputs/` hold. Each step started after the exit of the one before it. {V['IDLE_DEV']} {V['IDLE_REC']}
Another party's builds shared the machine during the round: durations say nothing about the proofs.

The checker is independent of Lean's own kernel in implementation (nanoda, a separate checker, fed by a separate
exporter); the check is NOT independent of this session, which also fixed the statements and directed the work,
nor of Lean's elaborator and of the exporter: the reviewed lean4export writes the export from the environment that
Lean compiled. It covers the new declarations and their dependency closure, exported from an isolated snapshot of
the final sources and checked by the pinned nanoda with controls. It covers nothing else.

## Result

**nanoda: `{Rr['nanoda']}`** (exit 0, empty standard error).

- The {c(n_checked)} declarations are the complete dependency closure of the {Rr['inv'][0]} constants that the two
  modules `TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean` and
  `TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean` define (all theorems; {Rr['inv'][2]} with
  private names). By defining module (step 8, `coverage/defining-modules-summary.json`): {json.dumps(bd)}.
  By kind: {c(kinds['thm'])} theorems, {c(kinds['def'])} definitions, {kinds['inductive']} inductive types,
  {kinds['ctor']} constructors, {kinds['rec']} recursors, {kinds['quot']} quotient primitives, {kinds['opaque']}
  opaque constant, {kinds['axiom']} axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly
  these, as a hard error otherwise.
- The export is exactly the closure of the selected roots ({S['outside_selected_closure']} declarations outside it,
  {S['missing_dependencies']} dependencies missing), and nanoda's count equals the number of declaration records
  indexed from the export's bytes.
- Read-back with the reviewed comparator: `{Rr['readback']}`
- One closed module lies in the import closure and is named in `coverage/closed-modules-in-closure.txt`
  ({Rr['closed']}); the chain compiles it as a dependency and displays none of its content.

## Controls (positive and negative; none computes a stage, a lap, a walk or a footprint)

Same binary and policy throughout.

- Positive: the reviewed audit's valid fixture, exit 0 (`{Rr['valid_out']}`); and the real export itself, above.
- Negative, the reviewed audit's two fixtures: an ill-typed body, exit 101 (the kernel's definitional-equality
  assertion); a forbidden axiom, exit 1 (`export file declares unpermitted axiom "AuditControl.forbidden"`).
- Negative, on this check's own export: FOUR mutation controls, one for each public theorem. In each, ONE record
  of the export is changed (the theorem is given its own statement expression as its body) and nothing else (one
  line of {c(S['lines'])} differs, in the body index only). Each mutated export was rejected with exit 101 on the
  same assertion: a type error found by the checker. The unmutated export's sha256 was the same after each.

  | public theorem | mutated line | wall time |
  |---|---|---|
{mut_rows}

## Root coverage, and source and export correspondence

- **Roots: exact coverage of the new declarations.** Lean lists every constant whose defining module is one of the
  two new modules: {Rr['inv'][0]} (`coverage/source-declarations.jsonl.txt`), all theorems, no definition; by
  module {Rr['bymod']}; {Rr['inv'][3]} partial helpers. All are safe and all are export roots
  (`coverage/focused-roots.txt`).
- **Closure of each public theorem** (`coverage/focused-summary.json`):

  | public theorem | declarations in its closure | of them new constants | other constants of this project |
  |---|---|---|---|
{clos_rows}

- **Agreement with the subagent's own inventory.** {V['INV_HB1']} {V['INV_REC']}
- **Sources.** The check built a snapshot of {Rr['mods'][0]} source files: the two new modules and their import
  closure inside `TurmiteLean` (`manifests/snapshot.sha256`); {Rr['built'][0]} modules were compiled afresh
  ({Rr['built'][2]} objects). The two snapshot files of this milestone: `LastVisit.lean`, sha256
  `{[l.split()[0] for l in new_snap if 'LastVisit' in l][0]}`; `SupportArcs.lean`, sha256
  `{[l.split()[0] for l in new_snap if 'SupportArcs.lean' in l][0]}`. {V['SNAPSHOT_CHECK']}
- **Export hash.** {c(S['bytes'])} bytes, {c(S['lines'])} lines, {c(S['expressions'])} expression records, sha256
  `{Rr['export'][1]}` (`manifests/exports_and_fixtures.sha256`; the export itself is not committed).
- **Tools.** lean4export `{Rr['tools']['lean4export']}`, nanoda `{Rr['tools']['nanoda_bin']}`, lean
  `{Rr['tools']['lean']}`: each equals the committed manifest of the reviewed audit
  (`docs/m6_nanoda_audit_record_evidence/`), before and after the run (`manifests/tools.sha256`).

## Not checked

Nothing outside the dependency closure of the {Rr['inv'][0]} roots; no executable behaviour; no stage, lap, walk
or footprint is computed anywhere in this check; the conformance examples of `../orchestrator_checks/` are not
part of the export (they are elaborated by Lean only). The check says nothing about whether a pair with the
theorems' hypotheses exists.

## Files

`configs/` the checker configurations; `controls/results.json` the control results; `coverage/` the inventories,
roots, records and defining-module tables; `logs/` each step's log and the joined module build logs; `manifests/`
the digests of the snapshot, the compiled objects, the tools, the export and the fixtures; `scripts/` the eleven
files of the chain as run for the run of record (the eight step scripts `s01` to `s08`, the module `common.py`
that they share and the two Lean programs that the steps run), their adapter, the runner, the inventory comparison, the comparison of
the snapshot with the worktree, and this README's generator with the generator of its values; `step_outputs/` the
two captured chain outputs, the comparison outputs and the values file of this README.
'''
# Re-flow: every block of prose (a paragraph, or the items of a list) is filled to 116 columns; headings, table rows and
# blank lines stay as they are. The words are asserted unchanged.
import textwrap
def reflow(text, width=116):
    outl = []
    for block in text.split('\n\n'):
        lines = block.split('\n')
        if all(l.lstrip().startswith(('|', '#')) or not l.strip() for l in lines):
            outl.append(block); continue
        items, tables = [], []
        for l in lines:
            st = l.lstrip()
            if st.startswith('|'): items.append(('raw', l)); continue
            ind = len(l) - len(st)
            if st.startswith('- ') or not items or items[-1][0] == 'raw': items.append(['item', ind + (2 if st.startswith('- ') else 0), l[:ind] + st])
            else: items[-1][2] += ' ' + st
        res = []
        for it in items:
            if it[0] == 'raw': res.append(it[1]); continue
            _, sub, t = it
            first = len(t) - len(t.lstrip())
            res.append(textwrap.fill(t.strip(), width=width, initial_indent=' ' * first, subsequent_indent=' ' * sub,
                                     break_long_words=False, break_on_hyphens=False))
        outl.append('\n'.join(res))
    new = '\n\n'.join(outl)
    assert new.split() == text.split(), 're-flow changed the words'
    return new
txt = reflow(txt)
open(out, 'w', encoding='utf-8').write(txt)
print('nanoda README written: %d lines, %d bytes, longest line %d | checked %d | same export in both runs: %s' % (txt.count('\n'), len(txt.encode()), max(len(l) for l in txt.split('\n')), n_checked, same_export))
