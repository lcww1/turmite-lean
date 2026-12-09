"""Step 5. Index of the literal export bytes (the reviewed index_export.py's parser, restricted to what this focused
audit needs): every declaration record with its kind and direct dependencies; checks that every dependency is
present, that the export is exactly the closure of the selected roots, that its only axioms are among the three
permitted ones, that every selected root is present with the kind Lean reports and (for theorems, definitions and
opaques) with a value, and that nanoda's count equals the number of records."""
import collections, json, re, sys
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from common import *

project = {n: (m, k, s) for n, m, k, s, ds in map(json.loads, (W / 'coverage/source-declarations.ndjson').open())}
selected = (W / 'coverage/focused-roots.txt').read_text().splitlines()
names = ['']; kids = []; ref = {}; rows = {}


def expressions(start):
    todo = list(start); seen = set(); constants = set()
    while todo:
        i = todo.pop()
        if i in seen: continue
        seen.add(i)
        if i in ref: constants.update(ref[i])
        todo.extend(kids[i])
    return constants


def add(kind, d, lineno, group=()):
    name = names[d['name']]
    assert name not in rows, ('duplicate name', name)
    if kind in ('thm', 'def', 'opaque'):
        assert 'value' in d and isinstance(d['value'], int)
    assert not d.get('isUnsafe') and d.get('safety', 'safe') == 'safe'
    rules = d.get('rules', [])
    deps = expressions([d['type']] + ([d['value']] if 'value' in d else []) + [v['rhs'] for v in rules])
    deps.update(group)
    if kind == 'quot': deps.update(['Eq', 'Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'])
    deps.discard(name)
    rows[name] = dict(name=name, kind=kind, line=lineno, has_value='value' in d, dependencies=sorted(deps))


meta = None
with (W / 'exports/focused.ndjson').open() as f:
    for line_number, line in enumerate(f, 1):
        d = json.loads(line)
        if 'in' in d:
            assert d['in'] == len(names)
            v = d.get('str', d.get('num'))
            prefix = names[v['pre']]
            names.append((prefix + '.' if prefix else '') + str(v.get('str', v.get('i'))))
        elif 'ie' in d:
            i = d.pop('ie')
            assert i == len(kids)
            (kind, v), = d.items()
            children = ()
            if kind == 'const': ref[i] = (names[v['name']],)
            elif kind == 'proj': ref[i] = (names[v['typeName']],); children = (v['struct'],)
            elif kind == 'natVal': ref[i] = ('Nat',)
            elif kind == 'strVal': ref[i] = ('String.ofList', 'Char.ofNat')
            elif kind == 'app': children = (v['fn'], v['arg'])
            elif kind in ('lam', 'forallE'): children = (v['type'], v['body'])
            elif kind == 'letE': children = (v['type'], v['value'], v['body'])
            else: assert kind in ('sort', 'bvar'), kind
            assert all(0 <= j < i for j in children)
            kids.append(children)
        elif 'il' in d:
            continue
        elif 'meta' in d:
            assert line_number == 1
            meta = d['meta']
            assert meta['format']['version'] == '3.1.0' and meta['lean']['version'] == '4.34.1', meta
        elif 'inductive' in d:
            groups = [('inductive', d['inductive']['types']), ('ctor', d['inductive']['ctors']), ('rec', d['inductive']['recs'])]
            members = {names[v['name']] for _, group in groups for v in group}
            for kind, group in groups:
                for v in group: add(kind, v, line_number, members)
        else:
            (kind, v), = d.items()
            assert kind in ('thm', 'def', 'opaque', 'axiom', 'quot'), kind
            add(kind, v, line_number)


def closure(roots):
    todo = list(roots); seen = set()
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n); todo.extend(rows[n]['dependencies'])
    return seen


all_deps = {d for v in rows.values() for d in v['dependencies']}
missing = sorted(all_deps.difference(rows))
assert not missing, missing[:10]
assert set(selected) <= set(rows), sorted(set(selected) - set(rows))[:10]
whole = closure(selected)
assert whole == set(rows), sorted(set(rows) - whole)[:10]
axioms = sorted(n for n, v in rows.items() if v['kind'] == 'axiom')
assert set(axioms) <= set(AXIOMS), axioms
pc = set(project) & set(rows)
assert pc == set(selected)
assert all(project[n][1] == rows[n]['kind'] and project[n][2] == 'safe' for n in pc)
assert all(rows[n]['has_value'] for n in pc if rows[n]['kind'] in ('thm', 'def', 'opaque'))
count = int(re.fullmatch(r'Checked (\d+) declarations with no errors\s*', (W / 'logs/focused-check.stdout').read_text())[1])
assert count == len(rows), (count, len(rows))
assert json.loads((W / 'logs/focused-check.json').read_text())['exit'] == 0
with (W / 'coverage/focused-records.ndjson').open('w') as o:
    for n, v in sorted(rows.items()): o.write(json.dumps(v, ensure_ascii=False, separators=(',', ':')) + '\n')
lib = sorted(n for n in rows if n.startswith('TurmiteLean.') and n not in pc)
results = dict(tag='focused', meta=meta, bytes=(W / 'exports/focused.ndjson').stat().st_size, lines=line_number, expressions=len(kids),
               checked=count, new_module_constants=len(pc), other_project_constants=len(lib), external=count - len(pc) - len(lib),
               axioms=axioms, kinds=collections.Counter(v['kind'] for v in rows.values()),
               new_module_kinds=collections.Counter(rows[n]['kind'] for n in pc),
               private_new=sum(1 for n in pc if n.startswith('_private.')), missing_dependencies=0, outside_selected_closure=0)
principal = [l for l in (W / 'coverage/principal-roots.txt').read_text().splitlines() if l] if (W / 'coverage/principal-roots.txt').exists() else []
per = {}
for n in principal:
    sub = closure([n])
    per[n] = dict(declarations=len(sub), new_modules=len(sub & pc), other_project=len([x for x in sub if x in lib]), axioms=sorted(sub & set(axioms)))
results['principal_roots'] = per
(W / 'coverage/focused-summary.json').write_text(json.dumps(results, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({k: v for k, v in results.items() if k != 'principal_roots'}, ensure_ascii=False))
for n, v in per.items():
    print('   %-62s %s' % (n, v))
