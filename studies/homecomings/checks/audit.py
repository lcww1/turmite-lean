"""Index a Lean 4.34.1 export and check the roots, dependency graph and strict Nanoda result."""
import hashlib, json, re
from array import array
from collections import Counter
from pathlib import Path
import sys

def audit(directory):
    if not __debug__: raise RuntimeError("Run without -O")
    d = Path(directory)
    roots = (d/'roots.txt').read_text().splitlines()
    src = d/'proofs.ndjson'
    names, nodes, links, refs = [''], array('I',[0]), array('I'), {}
    rows, digest = {}, hashlib.sha256()

    def add(k, rec, cluster=()):
        n = names[rec['name']]
        assert n not in rows and not rec.get('isUnsafe') and rec.get('safety','safe')=='safe', n
        deps = set(cluster)
        ids = [rec['type']] + [r['rhs'] for r in rec.get('rules',[])]
        if k in ('thm','opaque','def'):
            assert isinstance(rec['value'],int), n
            ids.append(rec['value'])
        seen = set()
        while ids:
            i = ids.pop()
            if i in seen: continue
            seen.add(i)
            deps.update(refs.get(i,()))
            ids.extend(links[nodes[i]:nodes[i+1]])
        if k == 'quot': deps.update(('Eq','Quot','Quot.mk','Quot.ind','Quot.lift'))
        deps.discard(n)
        rows[n] = (k, line_number, deps, rec.get('value'),rec['type'])

    with src.open('rb') as f:
        for line_number, line in enumerate(f,1):
            digest.update(line)
            x = json.loads(line)
            if 'in' in x:
                assert x['in'] == len(names)
                part = x.get('str',x.get('num'))
                base = names[part['pre']]
                names.append((base+'.' if base else '')+str(part.get('str',part.get('i'))))
            elif 'ie' in x:
                i=x.pop('ie')
                assert i+1 == len(nodes)
                (kind,v), = x.items()
                if kind=='const': refs[i]=(names[v['name']],)
                elif kind=='proj':
                    refs[i]=(names[v['typeName']],)
                    links.append(v['struct'])
                elif kind=='natVal': refs[i]=('Nat',)
                elif kind=='strVal': refs[i]=('String.ofList','Char.ofNat')
                elif kind=='app': links.extend((v['fn'],v['arg']))
                elif kind in ('lam','forallE'): links.extend((v['type'],v['body']))
                elif kind=='letE': links.extend((v['type'],v['value'],v['body']))
                else: assert kind in ('sort','bvar'), kind
                nodes.append(len(links))
            elif 'il' in x: continue
            elif 'meta' in x:
                assert line_number==1
                meta=x['meta']
                assert meta['format']['version']=='3.1.0' and meta['lean']['version']=='4.34.1'
            elif 'inductive' in x:
                ind=x['inductive']
                group=[(k,r) for k,field in [('inductive','types'),('ctor','ctors'),('rec','recs')] for r in ind[field]]
                members={names[r['name']] for k,r in group}
                for k,r in group: add(k,r,members)
            else:
                (k,r), = x.items()
                assert k in ('def','thm','opaque','axiom','quot'),k
                add(k,r)

    def closure(seed):
        seen, todo = set(), list(seed)
        while todo:
            n=todo.pop()
            if n in seen: continue
            seen.add(n)
            todo.extend(rows[n][2])
        return seen
    missing = set(roots)-rows.keys()
    assert len(set(roots))==len(roots)>0 and not missing,sorted(missing)[:10]
    assert all(rows[n][3] is not None for n in roots)
    assert closure(roots)==set(rows)
    axioms=sorted(n for n,r in rows.items() if r[0]=='axiom')
    assert axioms==sorted(['propext','Classical.choice','Quot.sound']),axioms
    log=(d/'nanoda.log').read_text()
    assert log.strip()==f"Checked {len(rows)} declarations with no errors",log[:200]
    assert (d/'nanoda.err').stat().st_size==0
    policy=json.loads((d/'strict.json').read_text())
    assert sorted(policy['permitted_axioms'])==axioms and policy['unpermitted_axiom_hard_error'] and not policy['unsafe_permit_all_axioms']
    text=(d/'statements.txt').read_text()
    assert all(('theorem '+n) in text for n in policy['pp_declars'])
    assert all(('axiom '+n) in text for n in axioms)
    out=['name\tkind\tline\tbody\ttype']
    for n in roots:
        k,ln,_,body,ty=rows[n]
        out.append(f'{n}\t{k}\t{ln}\t{body}\t{ty}')
    (d/'roots.tsv').write_text('\n'.join(out)+'\n')
    p='TurmiteLean.Redraw.Probability.'
    scopes={}
    statements={}
    for block in text.split('theorem ')[1:]:
        name=block.split()[0].split('.{')[0]
        assert name not in statements and ' :' in block,name
        statements[name]=block
    assert set(policy['pp_declars']) <= set(statements)
    forbidden={p+'Harris',p+'Square.Nonpercolation',p+'Square.recurrence_on_grid',p+'via_clusters',p+'Square.reduce_to_grid','sorryAx'}
    assert not forbidden.intersection(rows)
    for n in policy['pp_declars']:
        deps=closure([n])
        checks={
            'clockTail':['Rate.oneBlock','Rate.splitTransform','Rate.appendBlock','Rate.clockEvent','Bias.weatherSplit','Phase.elapsed'],
            'actualClock':['Rate.clockTail','Rate.zeroRate','Rate.advances','Rate.inverseClock','Rate.lapMean','Rate.shortBudget','Rate.shortShare'],
            'extractMean':['Rate.driftBound','Rate.cheapPrice','Rate.compactAverage','Rate.avgPos'],
            'stationaryCriterion':['Rate.fromHalf','Rate.toHalf','Rate.richTail','Rate.extractMean','Rate.reverseClip','Rate.clippedTotal','Rate.incompatible','Rate.clockTail'],
            'thresholdCriterion':['Rate.fromHalf','Rate.toHalf','Rate.richTail'],
            'fairClock':['Rate.actualClock','Rate.fromHalf'],
            'failureLaw':['Rate.stationaryCriterion','Rate.compactLaw','Rate.finiteTime','Rate.transferZero','Rate.stationaryLaw','Rate.timeEq','Rate.recordM'],
            'pivotal':['Rate.ascent','Rate.descent','Rate.walk'],
            'reversal':['Rate.codeCost','Rate.tilt','Rate.identify','Rate.entropyBound','Rate.codeLayer','Rate.cheap'],
            'uniqueness':['Rate.coupling','Rate.transmit','Rate.forceGap','Rate.pivotal','Rate.perimeter','Rate.cancellation'],
            'divergent':['Ports.flips','Ports.rightTail_meas'],
            'exclude':['Rate.divergent','Rate.uniqueness','Rate.reversal'],
            'exponential':['Rate.exclude','Rate.rare','Rate.mgf','Rate.finiteTests','Rate.capital','Rate.concentration'],
            'balancedClock':['Rate.zeroRate','Rate.exponential'],
            'zeroRate':['Rate.summableEvents']}
        for key in checks.get(n.split('.')[-1],[]):
            assert p+key in deps,(n,key)
        scopes[n]=dict(declarations=len(deps),axioms=sorted(deps.intersection(axioms)))
    report=dict(meta=meta,sha256=digest.hexdigest(),bytes=src.stat().st_size,lines=line_number,
                requested=len(roots),bodies=len(out)-1,closure=len(rows),axioms=axioms,
                excluded=sorted(forbidden),
                kinds=dict(Counter(r[0] for r in rows.values())),principal=scopes)
    (d/'audit.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(f"{len(roots)} roots with bodies, {len(rows)} declarations in the exact closure. Checked statements and dependency exclusions.")
    return rows

if __name__=='__main__': audit(sys.argv[1] if len(sys.argv)>1 else '.')
