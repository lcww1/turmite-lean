"""kie_records_concerned_r2.py -- the FINAL form (Phase 2) of kie_records_concerned.py. Reads (only) the genuine R-all
and R-prod-stage streams under W/iso/docs and W/stage, and the results.json of the X-evidence invocation given, where W
is the workdir of kie_audit_r2.py that holds it (the group folder is W/derived/evidence_<tag>), and writes
W/records_concerned_<tag>.txt (mode 'x'): for every record index that an X-evidence variant names, the record's
identity decoded unambiguously (every string component a JSON string with ensure_ascii, every numeric one a number),
its dependencies the same way, its text as hex and as repr.
Usage: python3 -I kie_records_concerned_r2.py W/derived/evidence_<tag>. ASCII."""
import json, os, re, sys

group = os.path.realpath(sys.argv[1])
A = os.path.dirname(os.path.dirname(group))
assert os.path.basename(os.path.dirname(group)) == 'derived' and os.path.isdir(os.path.join(A, 'iso', 'docs'))
results = json.load(open(os.path.join(group, 'results.json'), encoding='utf-8'))


def dec(enc):
    parts = enc.split('/')
    assert len(parts) == int(parts[0]) + 1
    return [bytes.fromhex(p[2:]).decode('utf-8') if p.startswith('s:') else int(p[2:]) for p in parts[1:]]


def records(path):
    lines = open(path, 'rb').read().decode('ascii').split('\n')[:-1]
    out = []
    for line in lines[1:-1]:
        f = line.split(' ')
        d = int(f[3])
        out.append((dec(f[2]), [dec(x) for x in f[4:4 + d]], bytes.fromhex(f[-1])))
    return out


docs = os.path.join(A, 'iso', 'docs')
ra = [n for n in os.listdir(docs) if n.startswith('kie_r_all_') and n.endswith('_evidence')]
assert len(ra) == 1
RA = records(os.path.join(docs, ra[0], 'plateau_terminal_sliding_kernel_identities.txt'))
ps = sorted(n for n in os.listdir(os.path.join(A, 'stage')) if n.startswith('prodstage_2'))[-1]
PS = records(os.path.join(A, 'stage', ps, 'plateau_terminal_sliding_kernel_identities.txt'))
tag = os.path.basename(group)
OUT = open(os.path.join(A, f'records_concerned_{tag}.txt'), 'x', encoding='utf-8')
OUT.write(f'records named by the X-evidence variants of {group}\nR-all stream: {ra[0]} ({len(RA)} records); '
          f'R-prod-stage stream: {ps} ({len(PS)} records)\n')
for row in results:
    src = PS if row['id'].startswith('U') else RA
    idxs = sorted({int(m) for m in re.findall(r'record (\d+)', row['what'] + ' ' + row.get('repaired_last', ''))})
    if row['id'] in ('T2',):
        idxs.append(len(src) - 1)
    OUT.write(f'\n{row["id"]}: {row["what"]} -- intended {row["intended"]}; repaired exit {row.get("repaired_exit", "?")}; '
              f'repaired last line {row.get("repaired_last", "")[:200]!r}'
              + (f'; parent exit {row["parent_exit"]}' if 'parent_exit' in row else '') + '\n')
    for i in idxs:
        if 0 <= i < len(src):
            name, deps, text = src[i]
            OUT.write(f'  record {i}: components {json.dumps(name, ensure_ascii=True)}; dependencies '
                      f'{json.dumps(deps, ensure_ascii=True)}; text hex {text.hex()}; text repr {text.decode("utf-8")!r}\n')
for label, src in (('R-all', RA),):
    for i, (name, deps, text) in enumerate(src):
        if name[-1] == 'terminal_sliding' or name[:1] == ['PaperReview'] or (len(name) >= 10 and name[-1] == 'review line\nfeed'):
            OUT.write(f'\n{label} record {i} (named in T4/S21/F-pub): components {json.dumps(name, ensure_ascii=True)}; '
                      f'dependencies {json.dumps(deps, ensure_ascii=True)}; text hex {text.hex()}; text repr {text.decode("utf-8")!r}\n')
OUT.close()
print(f'written: {os.path.join(A, "records_concerned_" + tag + ".txt")}; variants {len(results)}')
